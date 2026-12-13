import Formalizations.Roitman.Construction
import InfinitaryCombinatorics.Invariants.Classical

/-! Identification of the two minimum-cardinality predicates with the
library invariants. All witnesses live on ℕ. -/
namespace InfinitaryCombinatorics.Formalizations.Roitman
open Cardinal Invariants MADTheory

theorem mad_iff {A : Set (Set ℕ)} : IsMAD A ↔ MAD A := by
  constructor
  · rintro ⟨hi, hm, hp, hx⟩
    exact ⟨⟨hi, hm, fun _ ha _ hb h => hp ha hb h⟩, hx⟩
  · rintro ⟨⟨hi, hm, hp⟩, hx⟩
    exact ⟨hi, hm, fun _ ha _ hb h => hp _ ha _ hb h, hx⟩

theorem dominating_iff {D : Set (ℕ → ℕ)} : DominatingSet D ↔ Dominating D := Iff.rfl

theorem dominating_number_iff {κ : Cardinal} :
    IsDominatingNumber κ ↔ dominatingNumber = κ := by
  have h : IsDominatingNumber dominatingNumber :=
    ⟨exists_minimum_dominating, fun _ hd => minimumSize_le (dominating_iff.mp hd)⟩
  exact ⟨IsDominatingNumber_unique h, fun e => e ▸ h⟩

theorem mad_number_iff {κ : Cardinal} :
    IsAlmostDisjointnessNumber κ ↔ almostDisjointnessNumber = κ := by
  obtain ⟨A,ha,hc⟩ := exists_minimum_mad_nat
  have h : IsAlmostDisjointnessNumber almostDisjointnessNumber :=
    ⟨⟨A, mad_iff.mpr ha, hc⟩, fun _ hm => almostDisjointnessNumber_le (mad_iff.mp hm)⟩
  exact ⟨IsAlmostDisjointnessNumber_unique h, fun e => e ▸ h⟩

theorem dominating_to_mad {D : Set (ℕ → ℕ)} (hd : Dominating D) (hs : #D = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = ℵ₁ := by
  obtain ⟨A, ha, hc⟩ := dominating_aleph_one_implies_mad_aleph_one (dominating_iff.mpr hd) hs
  exact ⟨A, mad_iff.mp ha, hc⟩

theorem a_eq_aleph_one_of_d_eq_aleph_one (h : dominatingNumber = ℵ₁) :
    almostDisjointnessNumber = ℵ₁ :=
  mad_number_iff.mp (d_eq_aleph_one_implies_a_eq_aleph_one (dominating_number_iff.mpr h))

end InfinitaryCombinatorics.Formalizations.Roitman
