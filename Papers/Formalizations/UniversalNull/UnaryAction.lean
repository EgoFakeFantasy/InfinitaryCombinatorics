import Formalizations.UniversalNull.LaneModulus
import Formalizations.UniversalNull.PrefixCompose

/-! The random input has one binary stream. In 1^k 0 x the entire
suffix x is the payload. At the exceptional all-ones sequence use the
identity. In particular the encoding has no extra tail parameter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open RandomInput
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate UnaryMove_d / unaryMove_m (w P f a b) in M using I₀ :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(a,w) ∧ Formula.satisfies_extensionalEq_iff_eq(b,w)) ∨
    (∃ k ∈ w, ∃ l ∈ w, ∃ x ∈ P, ∃ y ∈ P,
      unary_sat_l(w,k,x,a) ∧ unary_sat_l(w,l,y,b) ∧ point_sat_l(f,k,x,l,y))⟫

set_predicate UnaryAction_d / unaryAction_m (w P f h) in M using I₀ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(h,P,P) ∧
    ∀ a b, entry_sat_l(a,b,h) → UnaryMove_d(w,P,f,a,b)⟫
end

variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)

include hw py in
theoremₛ decode_input (ha : M.mem a P) (ne : a ≠ w) :
    ∃ k, M.mem k w ∧ ∃ x, M.mem x P ∧ Unary_d pairs w k x a := by
  have sub := (py a).mp ha
  have miss : ∃ i, M.mem i w ∧ ¬ M.mem i a := by
    apply Classical.byContradiction
    intro no
    exact ne (Z.1.eq_of_same_members _ _ (fun i =>
      ⟨sub i,fun h => Classical.byContradiction fun v => no ⟨i,h,v⟩⟩))
  obtain_dep ⟨i,hi,off⟩ := miss
  obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
  obtain_dep ⟨k,hk,x,hx,c⟩ := unary_find Z hw py hn (fun on' => off (on' i s.predecessor_mem))
  exact ⟨k,(hw.isOrdinal kp).transitive n hn k hk,x,hx,c⟩

include hw py pieces in
theoremₛ unique_move (hb : M.mem b P) (hc : M.mem c P)
    (one : UnaryMove_d pairs w P f a b) (two : UnaryMove_d pairs w P f a c) : b = c := by
  rcases one with ⟨rfl,rfl⟩ | ⟨k,hk,l,_,x,hx,_,_,ax,yb,xy⟩
  · rcases two with ⟨_,rfl⟩ | ⟨k,hk,_,_,_,_,_,_,ax,_⟩
    · rfl
    exact ((unary_read Z ax).2 hk).elim
  rcases two with ⟨rfl,_⟩ | ⟨i,hi,j,_,u,hu,_,_,au,cv,uv⟩
  · exact ((unary_read Z ax).2 hk).elim
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py hk hi hx hu ax au
  obtain ⟨rfl,rfl⟩ := point_unique Z pieces xy uv
  exact unary_unique Z hw py hb hc yb cv

include hw py prod pieces in
theoremₛ unary_action : ∃ h, UnaryAction_d pairs w P f h := by
  obtainₛ h,ff,read := ⟪a ∈ P ↦ b ∈ P | b ∈ P ∧ unaryMove_sat_l(w,P,f,a,b)⟫ using pairs
  case total =>
    intro a ha
    by_cases eq : a = w
    · exact ⟨a,ha,.inl ⟨eq,eq⟩⟩
    obtain_dep ⟨k,hk,x,hx,ax⟩ := decode_input Z hw py ha eq
    obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z prod pieces hk hx
    obtain_dep ⟨b,hb,by'⟩ := unary_make Z hw py hl y
    exact ⟨b,hb,.inr ⟨k,hk,l,hl,x,hx,y,hy,ax,by',xy⟩⟩
  case unique => exact fun _ _ _ _ v u => unique_move Z hw py pieces v.1 u.1 v.2 u.2
  exact ⟨h,ff,fun a b ab => ((read a b).mp ab).2.2⟩

include hw py pieces in
theoremₛ send_code (act : UnaryAction_d pairs w P f h)
    (ha : M.mem a P) (hb : M.mem b P) (hk : M.mem k w) (hl : M.mem l w)
    (hx : M.mem x P) (hy : M.mem y P)
    (ax : Unary_d pairs w k x a) (yb : Unary_d pairs w l y b) (xy : Point_d M f k x l y) :
    ent a b h := by
  obtain_dep ⟨c,hc,ac⟩ := act.1.2.2 a ha
  exact unique_move Z hw py pieces hc hb (act.2 a c ac)
    (.inr ⟨k,hk,l,hl,x,hx,y,hy,ax,yb,xy⟩) ▸ ac

include pieces in
theoremₛ outside_fixed (full : M.MemberSubset N a) (act : UnaryMove_d pairs w P f a b)
    (hw : M.IsOmega w) (py : pow P w) (ha : M.mem a P) (hb : M.mem b P) : a = b := by
  rcases act with ⟨rfl,rfl⟩ | ⟨k,_,l,_,x,_,y,_,ax,yb,xy⟩
  · rfl
  have off : ¬ M.mem k N := fun h => (unary_read Z ax).2 (full k h)
  obtain ⟨rfl,rfl⟩ := (pieces.2 k x l y xy).1 (.inl off)
  exact unary_unique Z hw py ha hb ax yb

theoremₛ undo_move (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (one : UnaryMove_d pairs w P f a b) : UnaryMove_d pairs w P g b a := by
  rcases one with ⟨rfl,rfl⟩ | ⟨k,hk,l,hl,x,hx,y,hy,ax,yb,xy⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨l,hl,k,hk,y,hy,x,hx,yb,ax,(rev l y k x).mpr xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
