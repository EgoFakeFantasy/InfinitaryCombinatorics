import Formalizations.MeetingMADNegative.Budget
import Mathlib.Tactic

/-!
# Actual fixed weighted source, split into finite interval packets

Arbitrary weights tending to zero are put on a partition of the ENTIRE
natural numbers. No positive subsequence restriction is taken. The
source row maxima have summable width-weight budget.
-/
namespace Formalizations.MeetingMADNegative
open scoped ENNReal BigOperators

structure FixedWeightRows (v : ℕ → ℝ≥0∞) (h sizeMin : ℕ → ℕ) where
  k : ℕ → ℕ
  encode : (Σ n, Fin (k n)) ≃ ℕ
  m : ℕ → ℝ≥0∞
  k_pos : ∀ n, 0 < k n
  k_large : ∀ n, sizeMin n ≤ k n
  m_finite : ∀ n, m n < ∞
  weight_le : ∀ n i, v (encode ⟨n,i⟩) ≤ m n
  sum_budget : (∑' n, ((h n+1 : ℕ) : ℝ≥0∞)*m n) < ∞

theorem FixedWeightRows.width_sum {v h sizeMin} (R : FixedWeightRows v h sizeMin) :
    (∑' n, (h n : ℝ≥0∞)*R.m n) < ∞ := by
  apply lt_of_le_of_lt _ R.sum_budget
  apply tsum_le_tsum
  intro n
  change (h n : ℝ≥0∞)*R.m n ≤ ((h n+1 : ℕ) : ℝ≥0∞)*R.m n
  gcongr
  omega

theorem FixedWeightRows.max_sum {v h sizeMin} (R : FixedWeightRows v h sizeMin) :
    (∑' n, R.m n) < ∞ := by
  apply lt_of_le_of_lt _ R.sum_budget
  apply tsum_le_tsum
  intro n
  have ho : (1 : ℝ≥0∞) ≤ ((h n+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  simpa only [one_mul] using (mul_le_mul_of_nonneg_right ho (bot_le : 0 ≤ R.m n))

/-- A strictly increasing sequence of interval endpoints from zero
indexes every source position exactly once. -/
theorem interval_sigma_equiv (cut : ℕ → ℕ) (hzero : cut 0 = 0)
    (hstep : ∀ n, cut n < cut (n+1)) :
    ∃ e : (Σ n, Fin (cut (n+1)-cut n)) ≃ ℕ, ∀ n i, e ⟨n,i⟩ = cut n+i.val := by
  classical
  have hmono : ∀ {n m}, n ≤ m → cut n ≤ cut m := by
    intro n m h
    induction h with
    | refl => exact le_rfl
    | @step m hm ih => exact ih.trans (hstep m).le
  have hlen : ∀ n, n ≤ cut n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have hh := hstep n; omega
  let f : (Σ n, Fin (cut (n+1)-cut n)) → ℕ := fun x => cut x.1+x.2.val
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      rcases x with ⟨n,i⟩
      rcases y with ⟨m,j⟩
      have hi := i.isLt
      have hj := j.isLt
      change cut n+i.val = cut m+j.val at he
      have hnm : n = m := by
        rcases lt_trichotomy n m with h | h | h
        · have hle := hmono (show n+1 ≤ m by omega)
          omega
        · exact h
        · have hle := hmono (show m+1 ≤ n by omega)
          omega
      subst m
      congr
      apply Fin.ext
      omega
    · intro x
      have hx : ∃ n, x < cut (n+1) := ⟨x,by have hh := hlen (x+1); omega⟩
      let n := Nat.find hx
      have hhi : x < cut (n+1) := Nat.find_spec hx
      have hlo : cut n ≤ x := by
        by_cases hn : n=0
        · rw [hn,hzero]; exact Nat.zero_le _
        · have hp : n-1 < n := Nat.sub_lt (Nat.pos_of_ne_zero hn) (by decide)
          have hnot := Nat.find_min hx hp
          have he : n-1+1=n := by omega
          rw [he] at hnot
          exact Nat.le_of_not_gt hnot
      let i : Fin (cut (n+1)-cut n) := ⟨x-cut n,by omega⟩
      exact ⟨⟨n,i⟩,by change cut n+(x-cut n)=x; omega⟩
  exact ⟨Equiv.ofBijective f hf,fun n i => rfl⟩

/-- For any fixed finite-valued nonnegative weights tending to zero,
choose genuine finite source intervals with arbitrary minimum arity and
summable total potential anchor width. -/
theorem fixed_weight_rows (v : ℕ → ℝ≥0∞) (h sizeMin : ℕ → ℕ)
    (vfinite : ∀ i, v i < ∞)
    (tail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, v i ≤ ε) :
    Nonempty (FixedWeightRows v h sizeMin) := by
  classical
  obtain ⟨ε,he,hesum⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  let g (n : ℕ) : ℝ≥0∞ := (ε n : ℝ≥0∞) / ((h n+1 : ℕ) : ℝ≥0∞)
  have hden (n : ℕ) : ((h n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (h n)
  have hpos (n : ℕ) : 0 < g n := ENNReal.div_pos
    (ENNReal.coe_ne_zero.mpr (he n).ne') (ENNReal.natCast_ne_top _)
  have hgfin (n : ℕ) : g n < ∞ := ENNReal.div_lt_top ENNReal.coe_ne_top (hden n)
  have hmul (n : ℕ) : ((h n+1 : ℕ) : ℝ≥0∞)*g n = ε n :=
    ENNReal.mul_div_cancel (hden n) (ENNReal.natCast_ne_top _)
  choose N hN using (fun n => tail (g n) (hpos n))
  let cut : ℕ → ℕ := Nat.rec 0 (fun n z => max (z+max 1 (sizeMin n)) (N (n+1)))
  have hs (n : ℕ) : cut (n+1) = max (cut n+max 1 (sizeMin n)) (N (n+1)) := rfl
  have hmin (n : ℕ) : cut n + max 1 (sizeMin n) ≤ cut (n+1) := by
    rw [hs]; exact le_max_left _ _
  have hstep (n : ℕ) : cut n < cut (n+1) := by
    have hm := hmin n
    omega
  have hlarge (n : ℕ) : sizeMin n ≤ cut (n+1)-cut n := by
    have hm := hmin n
    omega
  have hNcut (n : ℕ) (hn : n≠0) : N n ≤ cut n := by
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n => rw [hs]; exact le_max_right _ _
  obtain ⟨encode,hencode⟩ := interval_sigma_equiv cut rfl hstep
  let m : ℕ → ℝ≥0∞ := fun n => if n=0 then ∑ i ∈ Finset.range (cut 1), v i else g n
  have hmfin (n : ℕ) : m n < ∞ := by
    by_cases hn : n=0
    · simp only [m,hn,ite_true]
      exact ENNReal.sum_lt_top.mpr (fun i _ => vfinite i)
    · simpa [m,hn] using hgfin n
  have hrow (n : ℕ) (i : Fin (cut (n+1)-cut n)) :
      v (encode ⟨n,i⟩) ≤ m n := by
    rw [hencode]
    by_cases hn : n=0
    · subst n
      have hi := i.isLt
      have hbound : cut 0+i.val < cut 1 := by
        change i.val < cut 1 - 0 at hi
        change 0+i.val < cut 1
        omega
      simp only [m,ite_true]
      exact Finset.single_le_sum (fun _ _ => bot_le)
        (Finset.mem_range.mpr hbound)
    · simp only [m,hn,ite_false]
      exact hN n _ ((hNcut n hn).trans (Nat.le_add_right _ _))
  have hsum : (∑' n, ((h n+1 : ℕ) : ℝ≥0∞)*m n) < ∞ := by
    apply tsum_lt_top_of_eventual_bound _ (fun n => (ε n : ℝ≥0∞))
      (fun n => ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hmfin n))
      (hesum.trans (by simp)) 1
    intro n hn
    simp only [m,show n ≠ 0 by omega,ite_false]
    exact (hmul n).le
  exact ⟨⟨fun n => cut (n+1)-cut n,encode,m,
    fun n => Nat.sub_pos_of_lt (hstep n),hlarge,hmfin,hrow,hsum⟩⟩

#print axioms interval_sigma_equiv
#print axioms fixed_weight_rows

end Formalizations.MeetingMADNegative


