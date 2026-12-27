import Formalizations.CHBracket.HullSlice

/-!
# Short pairs and function graphs

Projection to the first coordinate bounds the size of each function
graph by that of its domain. This estimate turns closure under short
sets into closure under all short sequences.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G N X Y V W P C O
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

theorem entries (a : Sequence_d S A F) (b : Into_d S A F B) : Fn0_d A B F := by
  refine ⟨?_,?_,?_⟩
  · intro p m
    obtain ⟨x,h,y,t⟩ := a.1 _ m
    exact ⟨x,h,y,b _ h _ ⟨p,m,t⟩,t⟩
  · intro x h
    obtain ⟨y,t,_⟩ := a.2 _ h
    exact ⟨y,b _ h _ t,link.mp t⟩
  intro x h y _ z _ u v
  obtain ⟨_,_,l⟩ := a.2 _ h
  exact (l _ (link.mpr u)).symm.trans (l _ (link.mpr v))

namespace Scale
variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include M

theorem pair_short (p : Pair_d S P x y) : short P := by
  have inf : S.IsInfiniteCardinal I M.ω M.ω := ⟨ZF.omega_cardinal_l I M.zf M.hw,M.refl _⟩
  obtain ⟨o,e⟩ := KP.exists_empty M.kp
  have b : size o M.ω := ZF.exists_inclusionInjection M.zf I (fun _ m => (e _ m).elim)
  obtain ⟨u,f⟩ := KP.exists_insert M.kp o x
  have c := ZF.infinite_insert_l I M.zf M.hw inf b f
  refine ⟨M.ω,M.lt,ZF.infinite_insert_l I M.zf M.hw inf c (a := y) ?_⟩
  intro z
  rw [p,f]
  exact or_congr (or_iff_right (e _)).symm Iff.rfl

theorem graph_bound (f : Fn0_d A B F) : size F A := by
  have h := M.zf
  obtainₛ g, k, e := ⟪p ∈ F ↦ x ∈ A | ∃ y, kpair0_sat_l(p,x,y)⟫ using (pairing M.zfc)
  case bound =>
    rintro p x m ⟨y,t⟩
    obtain ⟨x',a,_,_,u⟩ := f.1 _ m
    exact (kpair_injective_l S u t).1 ▸ a
  case total =>
    intro p m
    obtain ⟨x,_,y,_,u⟩ := f.1 _ m
    exact ⟨x,y,u⟩
  case unique =>
    rintro p _ x y ⟨_,a⟩ ⟨_,b⟩
    exact (kpair_injective_l S a b).1
  refine ⟨g,k,fun p q x u v => ?_⟩
  obtain ⟨a,y,c⟩ := (e _ _).mp u
  obtain ⟨b,z,d⟩ := (e _ _).mp v
  obtain rfl := (fn0_function_l M.kp f).1.2 x y z ⟨p,c,a⟩ ⟨q,d,b⟩
  exact kpair_unique_l S h.1 c d

theorem kpair_in {Y : S.Domain}
    (close : ∀ P, S.MemberSubset P Y → short P → S.mem P Y)
    (a : S.mem x Y) (b : S.mem y Y) (t : KPair_d S p x y) : S.mem p Y := by
  have pair {P i j} (u : S.mem i Y) (v : S.mem j Y) (q : Pair_d S P i j) : S.mem P Y := by
    refine close _ (fun z h => ?_) (M.pair_short q)
    rcases (q _).mp h with rfl|rfl
    · exact u
    exact v
  obtain ⟨s,t,h,g,k⟩ := t
  exact pair (pair a a (P := s) (fun z => (h z).trans or_self_iff.symm)) (pair a b g) k

end Scale

namespace Slice
variable {M : Scale (S := S) κ} {L : Layer M} (Q : Slice L)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include Q

theorem paired (a : S.mem x Q.U) (b : S.mem y Q.U) (t : KPair_d S p x y) : S.mem p Q.U :=
  M.kpair_in Q.close a b t

theorem short_sequences : Short_d S Q.U κ := by
  intro a m F f t
  have g := entries f t
  apply Q.close _ _ ⟨a,m,M.graph_bound g⟩
  intro p h
  obtain ⟨x,b,y,c,d⟩ := g.1 _ h
  exact Q.paired (Q.low _ (M.ord.transitive _ m _ b)) c d

theorem same_size : SameSize_d S Q.U κ :=
  size_of_equinumerous M.kp (ZF.equinumerous_of_cardinalLessOrEqual M.zf I Q.small
    (ZF.exists_inclusionInjection M.zf I Q.low))

end Slice

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
