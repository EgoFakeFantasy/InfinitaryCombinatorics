import Formalizations.UniversalNull.LaneKey

/-! The action on two bit streams has a total inverse, and induces the
prescribed action on every actual keyed point, for arbitrary tail data. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)

include hw py prod hN pieces in
theoremₛ stream_total (ha : M.mem a P) (hx : M.mem x P) :
    ∃ b y, M.mem b P ∧ M.mem y P ∧ Stream_d pairs w P N f a x b y := by
  by_cases full : M.MemberSubset N a
  · exact ⟨a,x,ha,hx,.inl ⟨full,rfl,rfl⟩⟩
  obtain_dep ⟨k,hk,t,ht,ka⟩ := unary_find Z hw py hN full
  obtain_dep ⟨l,hl,y,hy,xy⟩ := point_at Z prod pieces ((hw.isOrdinal kp).transitive N hN k hk) hx
  have ln : M.mem l N := Classical.byContradiction fun no =>
    no (((pieces.2 k x l y xy).1 (.inr no)).1 ▸ hk)
  obtain_dep ⟨b,hb,lb⟩ := unary_make Z hw py hl t
  exact ⟨b,y,hb,hy,.inr ⟨k,hk,l,ln,t,ht,ka,lb,xy⟩⟩

include hw py hN pieces in
theoremₛ stream_unique (hb : M.mem b P) (hb' : M.mem b' P)
    (one : Stream_d pairs w P N f a x b y) (two : Stream_d pairs w P N f a x b' y') :
    b = b' ∧ y = y' := by
  rcases one with ⟨full,rfl,rfl⟩ | ⟨k,hk,l,hl,t,ht,ka,lb,xy⟩
  · rcases two with ⟨_,rfl,rfl⟩ | ⟨k,hk,_,_,_,_,ka,_⟩
    · exact ⟨rfl,rfl⟩
    exact ((unary_read Z ka).2 (full k hk)).elim
  rcases two with ⟨full,_,_⟩ | ⟨i,hi,j,_,u,hu,ia,jb,xy'⟩
  · exact ((unary_read Z ka).2 (full k hk)).elim
  have nw := (hw.isOrdinal kp).transitive.memberSubset hN
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py (nw k hk) (nw i hi) ht hu ka ia
  obtain ⟨rfl,rfl⟩ := point_unique Z pieces xy xy'
  exact ⟨unary_unique Z hw py hb hb' lb jb,rfl⟩

theoremₛ reverse_stream (rev : ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x)
    (one : Stream_d pairs w P N f a x b y) : Stream_d pairs w P N g b y a x := by
  rcases one with ⟨full,rfl,rfl⟩ | ⟨k,hk,l,hl,t,ht,ka,lb,xy⟩
  · exact .inl ⟨full,rfl,rfl⟩
  exact .inr ⟨l,hl,k,hk,t,ht,lb,ka,(rev l y k x).mpr xy⟩

include hw py prod hN pieces in
theoremₛ stream_point (hk : M.mem k w) (ht : M.mem t P)
    (ha : M.mem a P) (hx : M.mem x P) (hb : M.mem b P)
    (code : Unary_d pairs w k t a) (one : Stream_d pairs w P N f a x b y) :
    ∃ l, M.mem l w ∧ Unary_d pairs w l t b ∧ Point_d M f k x l y := by
  obtain_dep ⟨l,hl,y',_,xy⟩ := point_at Z prod pieces hk hx
  by_cases kn : M.mem k N
  · obtain_dep ⟨b',hb',lb⟩ := unary_make Z hw py hl t
    have ln : M.mem l N := Classical.byContradiction fun no =>
      no (((pieces.2 k x l y' xy).1 (.inr no)).1 ▸ kn)
    obtain ⟨rfl,rfl⟩ := stream_unique Z hw py hN pieces hb hb' one
      (.inr ⟨k,kn,l,ln,t,ht,code,lb,xy⟩)
    exact ⟨l,hl,lb,xy⟩
  obtain ⟨rfl,rfl⟩ := (pieces.2 k x l y' xy).1 (.inl kn)
  have sub : M.MemberSubset N k := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hN hk with eq | lt | gt
    · exact fun _ h => eq ▸ h
    · exact ((hw.isOrdinal kp).mem hk).transitive.memberSubset lt
    exact (kn gt).elim
  have full : M.MemberSubset N a := fun i h => (unary_read Z code).1 i (sub i h)
  obtain ⟨rfl,rfl⟩ := stream_unique Z hw py hN pieces hb ha one (.inl ⟨full,rfl,rfl⟩)
  exact ⟨k,hk,code,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
