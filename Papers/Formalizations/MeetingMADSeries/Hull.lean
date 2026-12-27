import Formalizations.MeetingMADSeries.Positive
import Formalizations.MeetingMAD.GrammarHull

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal InfinitaryCombinatorics.DoddJensen

/-- The exact same-domain F_sigma hull characterization directly yields
the measurable-inner-model lower bound. -/
theorem inner_measurable_of_no_MAD_with_actual_hull (I : SetIdeal ℕ)
    (fin : ∀ U : Set ℕ, U.Finite → I.Small (· ∈ U))
    (hull : ∃ H : SetIdeal ℕ, SquareHullWitness I H)
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) I) :
    HasInnerMeasurable.{0} :=
  inner_measurable_of_no_MAD_below_square I ((katetov_square_iff_actual_hull I fin).2 hull) fail

/-- No choice of a new family per hull is necessary. This is the same
universal family furnished by the native square theorem. -/
theorem one_mad_all_actual_hulls_of_no_inner_measurable (no : ¬HasInnerMeasurable.{0}) :
    ∃ A : Set (Set ℕ), SquareConeMAD A ∧
      ∀ I : SetIdeal ℕ, (∀ U : Set ℕ, U.Finite → I.Small (· ∈ U)) →
        (∃ H : SetIdeal ℕ, SquareHullWitness I H) → ¬Katetov (generatedIdeal A) I := by
  obtain ⟨A,hA⟩ := one_mad_all_square_cone_of_no_inner_measurable no
  exact ⟨A,hA,fun I fin hull => hA.2 ℕ I ((katetov_square_iff_actual_hull I fin).2 hull)⟩

end Formalizations.MeetingMAD