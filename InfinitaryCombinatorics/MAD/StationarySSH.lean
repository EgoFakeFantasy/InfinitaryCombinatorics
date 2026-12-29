import InfinitaryCombinatorics.PCF.MeetingThrough
import InfinitaryCombinatorics.MAD.CompleteSSH

/-!
# A local stationary obstruction to completely separable extensions

Only the singular cardinals strictly below the splitting number are
tested here. The strict bound ℵ₁ < 𝔟 is used when turning the meeting
families into the schedules for the extension construction.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
variable {B : Set (Set ℕ)}

theorem extension_of_nonstationary_pp
    (quiet : ∀ L < R0.splittingNumber, L.IsSingular → L.ord.cof = ℵ₁ →
      ¬ IsStationary (highCountablePp L)) (b : ℵ₁ < boundingNumber)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine extension_of_meeting b ?_ hb hc
  intro ρ lo hi
  have h : QuietThrough ρ := fun L le => quiet L (le.trans_lt hi)
  exact h.meeting (b.le.trans lo) le_rfl

theorem stationary_high_of_extension_failure (b : ℵ₁ < boundingNumber)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    ∃ L < R0.splittingNumber, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧
      IsStationary (highCountablePp L) := by
  by_contra! h
  exact fail (extension_of_nonstationary_pp h b hb hc)

/-- In particular, the failure of all completely separable MAD families
requires either the least possible bounding number or a stationary obstruction. -/
theorem bounding_or_stationary_of_no_complete
    (fail : ¬ ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    boundingNumber = ℵ₁ ∨ ∃ L < R0.splittingNumber, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧
      IsStationary (highCountablePp L) := by
  rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | b
  · exact Or.inl eq.symm
  obtain ⟨B,hb,hc⟩ := countable_seed
  refine Or.inr (stationary_high_of_extension_failure b hb hc ?_)
  rintro ⟨A,_,hA⟩
  exact fail ⟨A,hA⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
