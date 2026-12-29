import InfinitaryCombinatorics.PCF.LocalGuessingObstruction
import InfinitaryCombinatorics.MAD.StationarySSH

/-!
# Completely separable extensions below the first possible stationary obstruction

The bound on the splitting number includes the endpoint. Only cardinals
strictly below it enter the construction, even at singular splitting numbers.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
variable {B : Set (Set ℕ)}

theorem extension_of_splitting_le_aleph_omega_one (b : ℵ₁ < boundingNumber)
    (s : R0.splittingNumber ≤ ℵ_ ((ℵ₁ : Cardinal.{0}).ord))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_meeting b
    (fun _ lo hi => meeting_of_lt_aleph_omega_one (b.le.trans lo) (hi.trans_le s)) hb hc

theorem large_splitting_of_extension_failure (b : ℵ₁ < boundingNumber)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    ℵ_ ((ℵ₁ : Cardinal.{0}).ord) < R0.splittingNumber ∧
    ∃ L < R0.splittingNumber, ℵ_ ((ℵ₁ : Cardinal.{0}).ord) ≤ L ∧
      L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) := by
  obtain ⟨L,lt,hs,cf,h⟩ := stationary_high_of_extension_failure b hb hc fail
  have le := aleph_omega_one_le_of_singular hs cf
  exact ⟨le.trans_lt lt,L,lt,le,hs,cf,h⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
