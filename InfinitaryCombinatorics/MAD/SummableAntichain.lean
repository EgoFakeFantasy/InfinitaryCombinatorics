import InfinitaryCombinatorics.Filters.SummableQuotient
import InfinitaryCombinatorics.MAD.Spectrum
import Mathlib.Order.Antichain

/-!
# Katětov antichains of tall summable ideals

An almost disjoint family gives an antichain in the quotient modulo finite
sets. The summable-ideal embedding preserves its cardinality and reflects
every potential Katětov reduction. Maximality of the starting family is
only used to obtain a family of cardinality continuum.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Filter Topology
open PcfProject.Ideal (finiteSet)
open scoped NNReal

/-- No maximality, infinitude of the family or regularity of its size is needed. -/
theorem summable_antichain_of_ad {A : Set (Set ℕ)} (ha : ADFamily A) :
    ∃ F : Set (SetIdeal ℕ), #F = #A ∧ IsAntichain Katetov F ∧
      ∀ J ∈ F, J.IsProper ∧ Tall J ∧
        ∃ w : ℕ → ℝ≥0, (∀ k, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
          J = summableIdeal w := by
  obtain ⟨e,hspec,_⟩ := summable_quotient_embedding
  let g (a : A) := classOf (finiteSet ℕ) a.val
  let f (a : A) := e (g a)
  have eq (a b : A) (h : Katetov (f a) (f b)) : a = b := by
    have le : g a ≤ g b := e.map_rel_iff.mp h
    have sub : AlmostSubset a.val b.val := (modFin_le _ _).mp le
    have hi : (a.val ∩ b.val).Infinite :=
      ((AlmostSubset.refl a.val).inter sub).infinite (ha.1 _ a.property)
    apply Subtype.ext
    by_contra ne
    exact hi (ha.2 _ a.property _ b.property ne)
  have inj : Function.Injective f := by
    intro a b h
    exact eq a b (by rw [h]; exact Katetov.refl _)
  refine ⟨range f,mk_range_eq f inj,?_,?_⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
    exact fun h => ne (congrArg f (eq a b h))
  · rintro _ ⟨a,rfl⟩
    exact hspec (g a)

/-- Continuum many distinct proper tall summable ideals, pairwise
incomparable even under arbitrary Katětov reductions. -/
theorem summable_antichain_continuum :
    ∃ F : Set (SetIdeal ℕ), #F = 𝔠 ∧ IsAntichain Katetov F ∧
      ∀ J ∈ F, J.IsProper ∧ Tall J ∧
        ∃ w : ℕ → ℝ≥0, (∀ k, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
          J = summableIdeal w := by
  obtain ⟨A,hA,hc⟩ := spectrum_max.1
  obtain ⟨F,hF,ha,hs⟩ := summable_antichain_of_ad (A := A) hA.1.2
  exact ⟨F,hF.trans hc,ha,hs⟩

end InfinitaryCombinatorics.MADTheory
