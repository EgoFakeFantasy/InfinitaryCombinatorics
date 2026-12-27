import Formalizations.MeetingMADInner.NativeOrdinalInputs
import Formalizations.MeetingMADNamed.NamedConsequences
import Formalizations.MeetingMAD.UniversalConsequences

/-!
# One MAD family, a whole Katětov transfer class

The inner-model hypothesis is the native `HasInnerMeasurable` predicate
from the pinned Dodd–Jensen development. The direct finite derivative
calculus, complete ordinal reader timetable and source-local receivers
are imported from their independently audited modules.
-/
namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.DoddJensen
open Formalizations.MeetingMADInner

/-- Under no inner measurable, one actual ordinary MAD is simultaneously
nonreducible to every ideal in the square's Katětov down-cone. -/
theorem one_mad_all_square_cone_of_no_inner_measurable (no : ¬HasInnerMeasurable.{0}) :
    ∃ A : Set (Set ℕ), SquareConeMAD A := by
  obtain ⟨A,hA,hs⟩ := square_mad_of_no_inner_measurable no
  exact ⟨A,(squareConeMAD_iff A).2 ⟨hA,hs⟩⟩

/-- The same MAD family, not an ideal-dependent family, realizes all
named conclusions and the full universal transfer class. -/
theorem one_mad_all_named_and_covered_of_no_inner_measurable (no : ¬HasInnerMeasurable.{0}) :
    ∃ A : Set (Set ℕ), SquareConeMAD A ∧ NamedNonreductions (generatedIdeal A) := by
  obtain ⟨A,hA⟩ := one_mad_all_square_cone_of_no_inner_measurable no
  exact ⟨A,hA,named_nonreductions_of_square _ ((squareConeMAD_iff A).1 hA).2⟩

/-- The uniform lower-bound implication, for arbitrary sources on
countable carriers (indeed any native small-universe carrier). The
only premise is an actual Katětov reduction into the square ideal. -/
theorem inner_measurable_of_no_MAD_below_square {Z : Type} (J : SetIdeal Z)
    (hJ : Katetov J squareIdeal)
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) J) :
    HasInnerMeasurable.{0} := by
  by_contra no
  obtain ⟨A,hA⟩ := one_mad_all_square_cone_of_no_inner_measurable no
  exact fail ⟨A,hA.1,hA.2 Z J hJ⟩

/-- The precise deterministic complete-prefix grammar is all covered,
with its reserve law forced by finite union closure on any proper
native tagged carrier. -/
theorem inner_measurable_of_no_grammar_MAD (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D)
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) (grammarIdeal g height D res)) :
    HasInnerMeasurable.{0} :=
  inner_measurable_of_no_MAD_below_square _ (grammarIdeal_katetov_square g height D res hD) fail

theorem inner_measurable_of_no_edFin_MAD
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) edFinIdeal) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ edFin_katetov_square fail

theorem inner_measurable_of_no_clique_MAD (r : ℕ) (hr : 0 < r)
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) (krIdeal r)) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ (krIdeal_katetov_square r hr) fail

theorem inner_measurable_of_no_bounded_clique_MAD
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) graphBCIdeal) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ graphBC_katetov_square fail

theorem inner_measurable_of_no_finite_chromatic_MAD
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) graphFCIdeal) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ graphFC_katetov_square fail

theorem inner_measurable_of_no_solecki_MAD
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) soleckiIdeal) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ solecki_katetov_square fail

theorem inner_measurable_of_no_matrix_MAD (r : ℕ)
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) (matrixIdeal r)) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ (matrix_katetov_square r) fail

theorem inner_measurable_of_no_diagonal_matrix_MAD
    (fail : ¬∃ A : Set (Set ℕ), MAD A ∧ ¬Katetov (generatedIdeal A) matrixOmegaIdeal) :
    HasInnerMeasurable.{0} := inner_measurable_of_no_MAD_below_square _ matrixOmega_katetov_square fail

end Formalizations.MeetingMAD