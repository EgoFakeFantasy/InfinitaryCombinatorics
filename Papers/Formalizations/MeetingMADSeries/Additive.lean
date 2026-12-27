import Formalizations.MeetingMADSeries.Hull
import Formalizations.MeetingMAD.PBoundary
import Formalizations.MeetingMADAdditive

namespace Formalizations.MeetingMADSeries

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal InfinitaryCombinatorics.DoddJensen
open Formalizations.MeetingMAD Formalizations.MeetingMADAdditive
open scoped NNReal

/-- The exact additive-fragmented dichotomy identifies the intersection
with the new universal square class: its positive branch is precisely
ED_fin domination; the other branch contains a tall summable ideal and
is therefore outside the square down-cone. -/
theorem additive_square_iff_edFin {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) :
    Katetov (additiveIdeal C w) squareIdeal ↔ Katetov (additiveIdeal C w) edFinIdeal := by
  constructor
  · intro h
    rcases (additive_dichotomy hp).1 with e | s
    · exact e
    · obtain ⟨v,_,_,ht,hK⟩ := s
      have hfin : ∀ U : Set ℕ, U.Finite → (summableIdeal v).Small (· ∈ U) := by
        intro U hU
        rw [summable_eq_exh]
        exact (weight_submeasure v).finite_exh hU
      exact (no_tall_pIdeal_below_square (summableIdeal v) hfin ht (summable_pIdeal v) (hK.trans h)).elim
  · exact fun e => e.trans edFin_katetov_square

theorem natural_additive_square_iff_edFin {C : RowSystem} (P : NaturalPartition C)
    (w : ℕ → ℝ≥0) (hp : (naturalAdditiveIdeal C w).IsProper) :
    Katetov (naturalAdditiveIdeal C w) squareIdeal ↔ Katetov (naturalAdditiveIdeal C w) edFinIdeal := by
  constructor
  · intro h
    rcases (natural_additive_dichotomy P w hp).1 with e | s
    · exact e
    · obtain ⟨v,_,_,ht,hK⟩ := s
      have hfin : ∀ U : Set ℕ, U.Finite → (summableIdeal v).Small (· ∈ U) := by
        intro U hU
        rw [summable_eq_exh]
        exact (weight_submeasure v).finite_exh hU
      exact (no_tall_pIdeal_below_square (summableIdeal v) hfin ht (summable_pIdeal v) (hK.trans h)).elim
  · exact fun e => e.trans edFin_katetov_square

/-- Exact ordinary-domain additive class in the square down-cone. -/
theorem natural_additive_square_iff_no_tall_summable {C : RowSystem}
    (P : NaturalPartition C) (w : ℕ → ℝ≥0) (hp : (naturalAdditiveIdeal C w).IsProper) :
    Katetov (naturalAdditiveIdeal C w) squareIdeal ↔
      ¬ ∃ v : ℕ → ℝ≥0, Tall (summableIdeal v) ∧ Katetov (summableIdeal v) (naturalAdditiveIdeal C w) :=
  (natural_additive_square_iff_edFin P w hp).trans (natural_additive_edFin_iff_no_any_tall_summable P w hp)

/-- The positive additive branch therefore has the same native
measurable-inner-model lower bound, with the exact branch criterion. -/
theorem inner_measurable_of_no_positive_additive_MAD {C : RowSystem}
    (P : NaturalPartition C) (w : ℕ → ℝ≥0) (hp : (naturalAdditiveIdeal C w).IsProper)
    (hn : ¬ ∃ v : ℕ → ℝ≥0, Tall (summableIdeal v) ∧ Katetov (summableIdeal v) (naturalAdditiveIdeal C w))
    (fail : ¬ ∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) (naturalAdditiveIdeal C w)) :
    HasInnerMeasurable.{0} :=
  inner_measurable_of_no_MAD_below_square _ ((natural_additive_square_iff_no_tall_summable P w hp).2 hn) fail

end Formalizations.MeetingMADSeries
#print axioms Formalizations.MeetingMADSeries.additive_square_iff_edFin
#print axioms Formalizations.MeetingMADSeries.natural_additive_square_iff_edFin
#print axioms Formalizations.MeetingMADSeries.natural_additive_square_iff_no_tall_summable
#print axioms Formalizations.MeetingMADSeries.inner_measurable_of_no_positive_additive_MAD
