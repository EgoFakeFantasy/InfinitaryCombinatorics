import InfinitaryCombinatorics.Forcing.Boolean.BaireValues
import InfinitaryCombinatorics.Forcing.Boolean.Enumeration
import InfinitaryCombinatorics.Forcing.Boolean.Reaping

/-! Exact internal minima. The upper family and the obstruction for every
smaller internal ordinal together imply that the checked ordinal is still
initial. This argument needs no extra chain condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate BoundAt_d / boundAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) ∧ unbounded_sat_l(w,X)) ∧
    ∀ μ ∈ κ, belowBound_sat_l(w,μ)⟫

set_predicate DomAt_d / domAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) ∧ dominating_sat_l(w,X)) ∧
    ∀ μ ∈ κ, belowDom_sat_l(w,μ)⟫

set_predicate SplitAt_d / splitAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) ∧ splitting_sat_l(w,X)) ∧
    ∀ μ ∈ κ, belowSplit_sat_l(w,μ)⟫

set_predicate ReapingAt_d / reapingAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,κ) ∧ reaping_sat_l(w,X)) ∧
    ∀ μ ∈ κ, belowReaping_sat_l(w,μ)⟫

end

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem initial_of_minimal {A : U.model.Domain}
    (le : U.model.CardinalLessOrEqual U.pairs A (U.proj (ordName κ.ord)))
    (least : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      ¬ U.model.CardinalLessOrEqual U.pairs A μ) :
    U.model.IsCardinal U.pairs (U.proj (ordName κ.ord)) := by
  obtain ⟨f,hf⟩ := le
  refine ⟨U.ordinal _,?_⟩
  rintro μ hm ⟨g,hg⟩
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection zf U.pairs hg
  exact least μ hm (ZF.exists_compositionInjection zf U.pairs hf inv.1)

theorem bound_at (h : BoundingValue PartitionName PartitionName (leStar (B := B)) κ) :
    BoundAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowBound_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun x => value (args naturals x)
      (belowBound_m (.bound 0) (.bound 1)))
      (R := fun V x => BelowBound_d V.pairs (V.proj naturals) x)
    · intro x V
      rw [← V.truth, belowBound_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g size => V.below_bound h g size
  obtain ⟨_,g,size,hg⟩ := U.unbounded_family h
  have upper := U.family_le g size
  refine ⟨U.initial_of_minimal upper ?_,⟨_,upper,hg⟩,lower⟩
  intro μ hm le
  have small := lower μ hm
  let X := U.proj (family g)
  have witness : Unbounded_d U.pairs (U.proj naturals) X := hg
  obtain ⟨g,hg,all⟩ := small X le witness.1
  obtain ⟨f,hf,esc⟩ := witness.2 _ hg
  exact esc (all _ hf)

theorem dom_at (h : DominatingValue PartitionName PartitionName (leStar (B := B)) κ) :
    DomAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowDom_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun x => value (args naturals x)
      (belowDom_m (.bound 0) (.bound 1)))
      (R := fun V x => BelowDom_d V.pairs (V.proj naturals) x)
    · intro x V
      rw [← V.truth, belowDom_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g size => V.below_dom h g size
  obtain ⟨_,g,size,hg⟩ := U.dominating_family h
  have upper := U.family_le g size
  refine ⟨U.initial_of_minimal upper ?_,⟨_,upper,hg⟩,lower⟩
  intro μ hm le
  have small := lower μ hm
  let X := U.proj (family g)
  have witness : Dominating_d U.pairs (U.proj naturals) X := hg
  obtain ⟨g,hg,all⟩ := small X le witness.1
  obtain ⟨f,hf,hit⟩ := witness.2 _ hg
  exact all _ hf hit

theorem split_at (h : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    SplitAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowSplit_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun x => value (args naturals x)
      (belowSplit_m (.bound 0) (.bound 1)))
      (R := fun V x => BelowSplit_d V.pairs (V.proj naturals) x)
    · intro x V
      rw [← V.truth, belowSplit_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g size => V.below_split h g size
  obtain ⟨_,g,size,hg⟩ := U.splitting_family h
  have upper := U.family_le g size
  refine ⟨U.initial_of_minimal upper ?_,⟨_,upper,hg⟩,lower⟩
  intro μ hm le
  have small := lower μ hm
  let X := U.proj (family g)
  have witness : Splitting_d U.model (U.proj naturals) X := hg
  exact small X le witness

theorem reaping_at (h : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    ReapingAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  have lower : ∀ μ, U.model.mem μ (U.proj (ordName κ.ord)) →
      BelowReaping_d U.pairs (U.proj naturals) μ := by
    apply U.all_smaller (p := fun x => value (args naturals x)
      (belowReaping_m (.bound 0) (.bound 1)))
      (R := fun V x => BelowReaping_d V.pairs (V.proj naturals) x)
    · intro x V
      rw [← V.truth, belowReaping_sat_l V.pairs V.extensional]
      rfl
    · exact fun V _ g size => V.below_reaping h g size
  obtain ⟨_,g,size,hg⟩ := U.reaping_family h
  have upper := U.family_le g size
  refine ⟨U.initial_of_minimal upper ?_,⟨_,upper,hg⟩,lower⟩
  intro μ hm le
  have small := lower μ hm
  let X := U.proj (family g)
  have witness : Reaping_d U.model (U.proj naturals) X := hg
  obtain ⟨s,hs,all⟩ := small X le witness.1
  obtain ⟨x,hx,esc⟩ := witness.2 _ hs
  exact esc (all _ hx)

end Point
end InfinitaryCombinatorics.Forcing.Boolean
