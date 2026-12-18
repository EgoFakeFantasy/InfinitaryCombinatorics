import RectangleAppend

/-! Three interacting histories. No independence hypothesis on the filters. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
section
variable (M : Structure.{u})

set_predicate Split_d / split_m (S U) in M :=
  ⟪∀ i A T t, Pick_d(S,i,A,T,t) → ¬ Pick_d(U,i,A,T,t)⟫

set_predicate Holds_d / holds_m (F G H K P Q x p q i) in M :=
  ⟪∀ B R C J D V, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
    entry_sat_l(i,C,H) → entry_sat_l(i,J,K) → entry_sat_l(i,D,P) → entry_sat_l(i,V,Q) →
    Rect_d(B,R,C,J,D,V,x,p,q)⟫

set_predicate Joint_d / joint_m (F G H K P Q i) in M :=
  ⟪∀ B R C J D V, entry_sat_l(i,B,F) → entry_sat_l(i,R,G) →
    entry_sat_l(i,C,H) → entry_sat_l(i,J,K) → entry_sat_l(i,D,P) → entry_sat_l(i,V,Q) →
    Apart_d(B,R,C,J,D,V)⟫

def ActiveStep (i b B R B' R' D V D' V' : M.Domain) : Prop :=
  ∃ A T t, Row_next_d M i B R b A T t B' R' ∧ Named_d M D V b A T t ∧
    Row_next_d M i D V b A T t D' V'
end

/-- A pair of disjoint subplans of a third plan. Extra steps in
the upper row are allowed. -/
structure Fork (I : kpair_convention_l.Interpretation M)
    (w b δ F G H K P Q : M.Domain) : Prop where
  left : Row_system_d I δ F G b
  right : Row_system_d I δ H K b
  upper : Row_system_d I δ P Q b
  fs : Row_system_supp_d I false w F
  gs : Row_system_supp_d I false w H
  hs : Row_system_supp_d I false w P
  side : ∀ i, M.mem i δ → Column_d M F G P Q i
  other : ∀ i, M.mem i δ → Column_d M H K P Q i
  step : ∀ i j, M.mem j δ → M.SuccessorOf j i →
    ∀ B R C J D V B' R' C' J' D' V',
      ent i B F → ent i R G → ent i C H → ent i J K → ent i D P → ent i V Q →
      ent j B' F → ent j R' G → ent j C' H → ent j J' K → ent j D' P → ent j V' Q →
        (B' = B ∧ R' = R ∧ C' = C ∧ J' = J) ∨
        (C' = C ∧ J' = J ∧ ActiveStep M i b B R B' R' D V D' V') ∨
        (B' = B ∧ R' = R ∧ ActiveStep M i b C J C' J' D V D' V')

theoremₛ fork (hw : M.IsOmega w) (mat : Grid_d pairs w b δ X L)
    (f : Cell_d M L S F G) (g : Cell_d M L U H K) (h : Cell_d M L W F' G')
    (sw : M.MemberSubset S W) (uw : M.MemberSubset U W) (dis : Split_d M S U) :
    Fork pairs w b δ F G H K F' G' := by
  obtain ⟨sx,a⟩ := (mat.2.2.1 _ _ _).mp f
  obtain ⟨ux,c⟩ := (mat.2.2.1 _ _ _).mp g
  obtain ⟨wx,d⟩ := (mat.2.2.1 _ _ _).mp h
  have left := mat.2.2.2 _ _ _ _ _ _ f h sw
  have right := mat.2.2.2 _ _ _ _ _ _ g h uw
  have pw := (mat.2.1 _ wx).1
  refine ⟨a.1,c.1,d.1,a.2.1,c.2.1,d.2.1,left,right,?_⟩
  intro i j hj ij B R C J D V E I E' I' P Q hb hr hc ht hd hv he hi he' hi' hp hq
  have id' := d.1.conditions.1.transitive j hj i ij.predecessor_mem
  have top := branch Z hw pw d ij hd hv hp hq
  have side := branch Z hw (mat.2.1 _ ux).1 c ij hc ht he' hi'
  rcases branch Z hw (mat.2.1 _ sx).1 a ij hb hr he hi with
      ⟨A,T,t,sel,named,act⟩ | ⟨_,rfl,rfl⟩
  · have sel' := pick_mono sw sel
    rcases side with ⟨A',T',t',pick,_⟩ | ⟨_,rfl,rfl⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pick_unique pw sel' (pick_mono uw pick)
      exact (dis _ _ _ _ sel pick).elim
    rcases top with ⟨A',T',t',pick,n',next⟩ | ⟨off,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pick_unique pw sel' pick
      exact .inr (.inl ⟨rfl,rfl,A,T,t,act,n',next⟩)
    exact (off ⟨A,T,t,sel',(lift Z (a.1.stages i B R hb hr) (d.1.stages i D V hd hv)
      (left i id' B R D V hb hr hd hv) named).1⟩).elim
  rcases side with ⟨A,T,t,pick,named,act⟩ | ⟨_,rfl,rfl⟩
  · have sel' := pick_mono uw pick
    rcases top with ⟨A',T',t',sel,n',next⟩ | ⟨off,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pick_unique pw sel' sel
      exact .inr (.inr ⟨rfl,rfl,A,T,t,act,n',next⟩)
    exact (off ⟨A,T,t,sel',(lift Z (c.1.stages i C J hc ht) (d.1.stages i D V hd hv)
      (right i id' C J D V hc ht hd hv) named).1⟩).elim
  exact .inl ⟨rfl,rfl,rfl,rfl⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
