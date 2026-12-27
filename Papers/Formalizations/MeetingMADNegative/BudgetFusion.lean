import Formalizations.MeetingMADNegative.Budget
import Mathlib.Tactic

/-!
# Countable cost-accounted fusion

A level-fusion receipt consists of stage costs at the individual nodes
along an actual retained branch.  Only the new costs at strict-increase
positions are charged.  This theorem proves the required infinite sum
bound, including branchwise initial budgets and pointwise stabilization.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

noncomputable def increaseCharge (c : ℕ → ℕ → ℝ≥0∞) (j n : ℕ) : ℝ≥0∞ :=
  if c j n < c (j+1) n then c (j+1) n else 0

theorem cost_step_le (c : ℕ → ℕ → ℝ≥0∞) (j n : ℕ) :
    c (j+1) n ≤ c j n + increaseCharge c j n := by
  classical
  by_cases h : c j n < c (j+1) n
  · simp only [increaseCharge,h,ite_true]
    exact le_add_of_nonneg_left bot_le
  · simpa [increaseCharge,h] using le_of_not_gt h

/-- A finite sequence of refinements costs at most the original node
cost plus the sum of all strict-increase charges. -/
theorem cost_le_finite_charge (c : ℕ → ℕ → ℝ≥0∞) (n j : ℕ) :
    c j n ≤ c 0 n + ∑ i ∈ Finset.range j, increaseCharge c i n := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc]
      exact (cost_step_le c j n).trans (add_le_add ih le_rfl)

/-- On a final branch, actual node costs stabilize.  Summable stage charges
give the whole branch's budget; the old branch need only individually
have finite cost. -/
theorem fusion_cost_bound (c : ℕ → ℕ → ℝ≥0∞)
    (final ε : ℕ → ℝ≥0∞)
    (stable : ∀ n, ∃ j, c j n = final n)
    (budget : ∀ j, ∑' n, increaseCharge c j n ≤ ε j) :
    ∑' n, final n ≤ (∑' n, c 0 n) + ∑' j, ε j := by
  have hn : ∀ n, final n ≤ c 0 n + ∑' j, increaseCharge c j n := by
    intro n
    obtain ⟨j,hj⟩ := stable n
    rw [← hj]
    exact (cost_le_finite_charge c n j).trans
      (add_le_add le_rfl (sum_le_tsum (Finset.range j)))
  calc
    ∑' n, final n ≤ ∑' n, (c 0 n + ∑' j, increaseCharge c j n) :=
      tsum_le_tsum hn
    _ = (∑' n, c 0 n) + ∑' n, ∑' j, increaseCharge c j n :=
      tsum_add
    _ = (∑' n, c 0 n) + ∑' j, ∑' n, increaseCharge c j n := by
      rw [tsum_comm (f := fun n j => increaseCharge c j n)]
    _ ≤ (∑' n, c 0 n) + ∑' j, ε j :=
      add_le_add le_rfl (tsum_le_tsum budget)

/-- The strict-increase charges are covered by the actual selected
post-front tail in a stage.  Before the front there is no increase. -/
theorem charge_le_postfront (c : ℕ → ℕ → ℝ≥0∞)
    (front : ℕ → ℕ) (j : ℕ)
    (unchanged : ∀ n < front j, c (j+1) n = c j n) :
    ∑' n, increaseCharge c j n ≤
      ∑' n, if front j ≤ n then c (j+1) n else 0 := by
  classical
  apply tsum_le_tsum
  intro n
  by_cases h : front j ≤ n
  · simp only [h,ite_true,increaseCharge]
    split_ifs <;> simp
  · have he := unchanged n (by omega)
    simp [increaseCharge,h,he]

/-- Final budget is finite from exact uniform bounds on the new subtrees
beyond each actual front. -/
theorem fusion_finite_budget (c : ℕ → ℕ → ℝ≥0∞)
    (final ε : ℕ → ℝ≥0∞) (front : ℕ → ℕ)
    (stable : ∀ n, ∃ j, c j n = final n)
    (unchanged : ∀ j n, n < front j → c (j+1) n = c j n)
    (tail_budget : ∀ j,
      (∑' n, if front j ≤ n then c (j+1) n else 0) ≤ ε j)
    (old_finite : (∑' n, c 0 n) < ⊤)
    (charges_finite : (∑' j, ε j) < ⊤) :
    (∑' n, final n) < ⊤ := by
  apply lt_of_le_of_lt
    (fusion_cost_bound c final ε stable (fun j =>
      (charge_le_postfront c front j (unchanged j)).trans (tail_budget j)))
  exact ENNReal.add_lt_top.mpr ⟨old_finite,charges_finite⟩

#print axioms fusion_cost_bound
#print axioms charge_le_postfront
#print axioms fusion_finite_budget

end Formalizations.MeetingMADNegative

