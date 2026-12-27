import Formalizations.MeetingMADArithmetic.Boundary
import Formalizations.MeetingMADNamed.NamedConsequences

namespace Formalizations.MeetingMADArithmetic

open Set InfinitaryCombinatorics
open InfinitaryCombinatorics.SetIdeal
open Formalizations.MeetingMAD

/-- Native reduction interface. No idealhood of the arithmetic predicate is
assumed: any actual ideal extending its bounded-rank sets is excluded. -/
theorem no_katetov_square_of_cube (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natCubeSmall A → J.Small (· ∈ A)) :
    ¬Katetov J squareIdeal := by
  rintro ⟨f,hf⟩
  exact no_nat_cube_reduction f (fun A hA => hf A (hJ A hA))

theorem no_katetov_square_of_AP (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natAPSmall A → J.Small (· ∈ A)) :
    ¬Katetov J squareIdeal := by
  rintro ⟨f,hf⟩
  exact no_nat_AP_reduction f (fun A hA => hf A (hJ A hA))

theorem no_katetov_square_of_Folkman (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natFolkmanSmall A → J.Small (· ∈ A)) :
    ¬Katetov J squareIdeal := by
  rintro ⟨f,hf⟩
  exact no_nat_Folkman_reduction f (fun A hA => hf A (hJ A hA))

/-- All the already-verified named positive source ideals lie below the
square, so the same boundary follows by actual native transitivity. -/
theorem arithmetic_nonreductions_of_cube (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natCubeSmall A → J.Small (· ∈ A)) :
    NamedNonreductions J :=
  named_nonreductions_of_square J (no_katetov_square_of_cube J hJ)

theorem arithmetic_nonreductions_of_AP (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natAPSmall A → J.Small (· ∈ A)) :
    NamedNonreductions J :=
  named_nonreductions_of_square J (no_katetov_square_of_AP J hJ)

theorem arithmetic_nonreductions_of_Folkman (J : SetIdeal ℕ)
    (hJ : ∀ A : Set ℕ, natFolkmanSmall A → J.Small (· ∈ A)) :
    NamedNonreductions J :=
  named_nonreductions_of_square J (no_katetov_square_of_Folkman J hJ)

end Formalizations.MeetingMADArithmetic

