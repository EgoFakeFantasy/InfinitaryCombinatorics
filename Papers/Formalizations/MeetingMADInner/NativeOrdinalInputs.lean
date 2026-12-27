import Formalizations.MeetingMADInner.NativeCalendar
import Formalizations.MeetingMAD.GlobalEndpoint

/-! # The native no-inner-measurable square-MAD endpoint

All ordinal inputs of the compiled global detector and MAD construction
are supplied by the native Dodd–Jensen and ambient weak-square results.
No auxiliary calendar, successor frame, or regular-reader assumption
remains in the final theorem. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory MADTheory.ShelahPlate
open SetIdeal PcfProject.Ideal DoddJensen
open Formalizations.MeetingMAD

theorem successorFrameSupply_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0}) :
    SuccessorFrameSupply := by
  intro R Y κ d hb hY ord
  exact successorFrame_of_noInnerMeasurable no R Y d hY ord hb

/-- The fixed square-source Katětov obstruction, for all cardinal heights,
from exactly the library's native no-inner-measurable hypothesis. -/
theorem square_mad_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{0}) :
    ∃ A : Set (Set ℕ), MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal := by
  obtain ⟨T,hT,u,hu⟩ := reader_sequences_of_noInnerMeasurable no
  exact square_mad_from_ordinal_inputs hT u hu
    (readerSupplyOnRegular_of_noInnerMeasurable no) (successorFrameSupply_of_noInnerMeasurable no)

/-- The literal failure of existence has the measurable-inner-model
lower bound. -/
theorem inner_measurable_of_no_square_mad
    (fail : ¬ ∃ A : Set (Set ℕ), MAD A ∧ ¬ Katetov (generatedIdeal A) squareIdeal) :
    HasInnerMeasurable.{0} :=
  Classical.byContradiction fun no => fail (square_mad_of_no_inner_measurable no)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.successorFrameSupply_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.square_mad_of_no_inner_measurable
#print axioms Formalizations.MeetingMADInner.inner_measurable_of_no_square_mad