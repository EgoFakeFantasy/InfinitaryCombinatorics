import Formalizations.CHBracket.RelativeRegular

/-!
# Small squares and the canonical well-order of pairs

Below an uncountable initial ordinal the square of a bounded initial
segment has smaller cardinality. Hence every proper initial segment of
the canonical order on pairs has order type below the cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

variable (z : S.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)
include z

theorem le_comp {x y b} (h : S.CardinalLessOrEqual J x y) (k : S.CardinalLessOrEqual J y b) :
    S.CardinalLessOrEqual J x b := by
  obtain ⟨_,m⟩ := h
  obtain ⟨_,n⟩ := k
  exact ZF.exists_compositionInjection z _ m n

theorem no_down (h : Start_d S κ) {a} (m : S.mem a κ) :
    ¬ S.CardinalLessOrEqual J κ a := by
  intro c
  have o := cardinal (ZF.modelsKP z) h
  exact o.2 _ m (ZF.equinumerous_of_cardinalLessOrEqual z _
    (ZF.exists_inclusionInjection z _ (o.1.transitive _ m)) c)

theorem larger_below (h : Start_d S κ) {a b} (m : S.mem a κ) (n : S.mem b κ) :
    ∃ d, S.mem d κ ∧ S.mem a d ∧ S.mem b d := by
  have o := (cardinal (ZF.modelsKP z) h).1
  have next := (limit z h).2.2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (o.mem m) (o.mem n) with rfl|t|t
  · obtain ⟨d,u,v⟩ := next _ m
    exact ⟨_,u,v,v⟩
  · obtain ⟨d,u,v⟩ := next _ n
    exact ⟨_,u,(o.mem u).transitive _ v _ t,v⟩
  obtain ⟨d,u,v⟩ := next _ m
  exact ⟨_,u,v,(o.mem u).transitive _ v _ t⟩

theorem square_bound (h : Start_d S κ) {m s B} (t : S.mem m κ) (r : S.SuccessorOf s m)
    (p : S.IsCartesianProduct J B s s) :
    ∃ a, S.mem a κ ∧ S.CardinalLessOrEqual J B a := by
  obtain ⟨w,hw⟩ := ZF.exists_omega z
  have k := cardinal (ZF.modelsKP z) h
  obtain ⟨d,u,v,b⟩ := larger_below z h t (uncountable z h hw)
  have o := k.1.mem u
  have sm : S.MemberSubset s d := by
    intro x xw
    exact ((r _).mp xw).elim (o.transitive _ v _) (fun e => (z.1.eq_of_same_members _ _ e).symm ▸ v)
  obtain ⟨X,q⟩ := ZF.exists_cartesianProduct z J d d
  have small : S.MemberSubset B X := by
    intro x xt
    obtain ⟨a,i,c,j,e⟩ := (p x).mp xt
    exact (q x).mpr ⟨_,sm _ i,_,sm _ j,e⟩
  obtain ⟨a,f,ak,ac,g⟩ := ZF.small_enumeration_l J z k u
    (ZF.exists_inclusionInjection z J (show S.MemberSubset d d from fun _ t => t))
  have enough := ZF.exists_inclusionInjection z J (o.transitive _ b)
  obtain ⟨_,e⟩ := Structure.Equinumerous.symm z J ⟨f,g⟩
  have ia : S.IsInfiniteCardinal J w a := ⟨ac,le_comp z enough ⟨_,e.1⟩⟩
  have ar := ZF.infiniteCardinal_selfMultiplication z J hw (ZF.omega_cardinal_l J z hw) ia
  have l := ZF.cartesianSquare_cardinalLessOrEqual_of_selfMultiplication z J ⟨ac,f,g⟩ q ar
  exact ⟨a,ak,le_comp z (ZF.exists_inclusionInjection z J small) l⟩

theorem square_initial (h : Start_d S κ) {X η F} (c : Oc_square_d κ X η F) :
    S.MemberSubset η κ := by
  obtain ⟨R,r,b,d⟩ := c.collapse_l z
  have k := cardinal (ZF.modelsKP z) h
  have a : S.IsCanonicalOrdinalPairOrderType J η κ :=
    ⟨X,R,r,r.isSetCodedWellOrder z k.1,F,b,d⟩
  have no : ¬ S.mem κ η := by
    intro w
    obtain ⟨z₀,s,Y,Z,t,j,p,u,v⟩ :=
      a.member_equinumerous_predecessorSet_boundedByMaximumSquare z J k.1 w
    obtain ⟨x,hx,l⟩ := square_bound z h t j p
    obtain ⟨_,i⟩ := v.symm z J
    exact no_down z h hx (le_comp z ⟨_,i.1⟩
      (le_comp z (ZF.exists_inclusionInjection z J u) l))
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) c.2.2.1 k.1 with rfl|e|e
  · exact fun _ m => m
  · exact k.1.transitive _ e
  exact False.elim (no e)

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
