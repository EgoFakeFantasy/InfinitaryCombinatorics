import Formalizations.MeetingMADNamed.NamedMatrixMap
import Formalizations.MeetingMADNamed.NamedEDFin
import Formalizations.MeetingMADNamed.NamedSolecki
import InfinitaryCombinatorics.MAD.Ideal

/-!
# Simultaneous named consequences of the actual square source

The premise is a single nonreduction from the generated ideal of one
actual ordinary infinite MAD family to the checked square ideal.
No separate hypotheses about named ideal transfer or family existence
are used in this file.
-/

namespace Formalizations.MeetingMAD

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal

structure NamedNonreductions (I : SetIdeal ℕ) : Prop where
  edFin : ¬Katetov I edFinIdeal
  allClique : ∀ r : ℕ, 0 < r → ¬Katetov I (krIdeal r)
  boundedClique : ¬Katetov I graphBCIdeal
  finiteChromatic : ¬Katetov I graphFCIdeal
  solecki : ¬Katetov I soleckiIdeal
  allMatrix : ∀ r : ℕ, 0 < r → ¬Katetov I (matrixIdeal r)
  diagonalMatrix : ¬Katetov I matrixOmegaIdeal

theorem named_nonreductions_of_square (I : SetIdeal ℕ)
    (h : ¬Katetov I squareIdeal) : NamedNonreductions I where
  edFin := fun hJ => h (hJ.trans edFin_katetov_square)
  allClique r hr := fun hJ => h (hJ.trans (krIdeal_katetov_square r hr))
  boundedClique := fun hJ => h (hJ.trans graphBC_katetov_square)
  finiteChromatic := fun hJ => h (hJ.trans graphFC_katetov_square)
  solecki := fun hJ => h (hJ.trans solecki_katetov_square)
  allMatrix r _ := fun hJ => h (hJ.trans (matrix_katetov_square r))
  diagonalMatrix := fun hJ => h (hJ.trans matrixOmega_katetov_square)

/-- The very same ordinary MAD family realizes all named conclusions. -/
theorem same_mad_all_named_of_square
    (h : ∃ A : Set (Set ℕ), InfinitaryCombinatorics.MAD A ∧
      ¬Katetov (generatedIdeal A) squareIdeal) :
    ∃ A : Set (Set ℕ), InfinitaryCombinatorics.MAD A ∧
      ¬Katetov (generatedIdeal A) squareIdeal ∧
      NamedNonreductions (generatedIdeal A) := by
  obtain ⟨A,hA,hK⟩ := h
  exact ⟨A,hA,hK,named_nonreductions_of_square _ hK⟩

end Formalizations.MeetingMAD


