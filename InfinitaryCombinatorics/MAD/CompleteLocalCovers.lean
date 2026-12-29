import InfinitaryCombinatorics.MAD.CompleteSSH
import InfinitaryCombinatorics.PCF.LocalGuessingObstruction
import InfinitaryCombinatorics.PCF.MeetingObstruction

/-!
# Joint local obstructions to completely separable extensions

Both witnesses come from the same failed meeting instance. This
permits larger countable covering numbers at small bases, up to the
first possible height of a stationary obstruction.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
variable {B : Set (Set ℕ)}

theorem joint_obstruction_of_extension_failure (b : ℵ₁ < boundingNumber)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    ∃ κ, boundingNumber ≤ κ ∧ κ < R0.splittingNumber ∧ ¬ ShelahGuessing.H ℵ₁ κ ∧
      (∃ L ≤ κ, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L)) ∧
      ∃ ρ < κ, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ κ < countableCof ρ ∧
        ∀ μ < ρ, ℵ₀ < μ → countableCof μ ≤ κ := by
  have miss : ∃ κ, boundingNumber ≤ κ ∧ κ < R0.splittingNumber ∧
      ¬ ShelahGuessing.H ℵ₁ κ := by
    by_contra none
    apply fail
    refine extension_of_meeting b ?_ hb hc
    intro κ lo hi
    by_contra bad
    exact none ⟨κ,lo,hi,bad⟩
  obtain ⟨κ,lo,hi,bad⟩ := miss
  have big := b.le.trans lo
  exact ⟨κ,lo,hi,bad,stationary_high_of_not_meeting big bad,first_gap_of_not_meeting big bad⟩

/-- Only bases whose successor is strictly below the splitting number
enter the hypothesis. The floor for the bound is independent of ρ. -/
theorem extension_of_local_covers
    (bounds : ∀ ρ : Cardinal.{0}, ρ.IsSingular → ρ.ord.cof = ℵ₀ →
      Order.succ ρ < R0.splittingNumber →
      countableCof ρ ≤ max (max boundingNumber (ℵ_ (ℵ₁ : Cardinal.{0}).ord)) (Order.succ ρ))
    (b : ℵ₁ < boundingNumber) (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  by_contra fail
  obtain ⟨κ,lo,hi,_,⟨L,le,hs,cf,_⟩,ρ,lt,sing,cof,jump,_⟩ :=
    joint_obstruction_of_extension_failure b hb hc fail
  have floor := max_le lo ((aleph_omega_one_le_of_singular hs cf).trans le)
  have next := Order.succ_le_of_lt lt
  exact jump.not_ge ((bounds ρ sing cof (next.trans_lt hi)).trans (max_le floor next))

end InfinitaryCombinatorics.MADTheory.ShelahPlate
