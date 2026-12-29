import InfinitaryCombinatorics.PCF.SingularWeakCover
import InfinitaryCombinatorics.PCF.TimedCofObstruction

/-!
# The first countable covering gap below a failed meeting instance

The first gap is strictly below the ambient cardinal, even when that
cardinal is itself singular of countable cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal
universe u
variable {κ : Cardinal.{u}}

theorem first_gap_of_not_meeting (big : ℵ₁ ≤ κ) (fail : ¬ ShelahGuessing.H ℵ₁ κ) :
    ∃ ρ < κ, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ κ < countableCof ρ ∧
      ∀ μ < ρ, ℵ₀ < μ → countableCof μ ≤ κ := by
  have gap : ∃ τ < κ, ℵ₀ < τ ∧ Order.succ κ ≤ countableCof τ := by
    by_contra none
    exact fail (meeting_of_local_countableCof big fun τ lt high =>
      lt_of_not_ge fun jump => none ⟨τ,lt,high,jump⟩)
  obtain ⟨τ,lt,high,jump⟩ := gap
  obtain ⟨ρ,_,hs,cf,large,below⟩ := first_countableCof_obstruction
    (isRegular_succ (aleph0_lt_aleph_one.le.trans big))
    (fun h => jump.not_gt (h τ (lt.trans (Order.lt_succ _)) high))
  have le : ρ ≤ τ := le_of_not_gt fun h => jump.not_gt (below τ h high)
  exact ⟨ρ,le.trans_lt lt,hs,cf,Order.succ_le_iff.mp large,
    fun μ l h => Order.lt_succ_iff.mp (below μ l h)⟩

theorem meeting_of_singular_covers (big : ℵ₁ ≤ κ)
    (bounds : ∀ ρ < κ, ρ.IsSingular → ρ.ord.cof = ℵ₀ → countableCof ρ ≤ κ) :
    ShelahGuessing.H ℵ₁ κ := by
  by_contra fail
  obtain ⟨ρ,lt,hs,cf,jump,_⟩ := first_gap_of_not_meeting big fail
  exact jump.not_ge (bounds ρ lt hs cf)

end InfinitaryCombinatorics.PCF
