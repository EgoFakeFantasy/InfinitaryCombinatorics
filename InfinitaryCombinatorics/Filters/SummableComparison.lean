import InfinitaryCombinatorics.Filters.Summable

/-!
# Comparison estimates for summable ideals

An arbitrary Katětov map into a tall summable ideal has uniformly small
fibers after deleting one finite initial segment of its domain. This gives
a bound on the pullback of an initial segment enlarged by a small set.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal NNReal

variable {u v : ℕ → ℝ≥0} {s : Set ℕ}

theorem summable_finite (w : ℕ → ℝ≥0) (hs : s.Finite) :
    (summableIdeal w).Small (· ∈ s) :=
  (weight_submeasure w).exh_fin ((weight_submeasure w).finite_exh hs)

theorem summable_tail (hs : (summableIdeal u).Small (· ∈ s)) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ n : ℕ, weight u (s \ Iio n) ≤ ε := by
  rw [summable_eq_exh] at hs
  exact hs ε he

/-- Decreasing weights, up to finitely many exceptions, enlarges the ideal. -/
theorem summable_le_of_eventually_le (h : ∃ N, ∀ k ≥ N, v k ≤ u k) :
    PcfProject.Ideal.Le (summableIdeal u) (summableIdeal v) := by
  obtain ⟨N,hN⟩ := h
  intro p hp
  rw [summable_eq_exh v]
  intro ε he
  obtain ⟨n,hn⟩ := summable_tail (u := u) (s := {k | p k}) hp he
  refine ⟨max n N, le_trans ?_ hn⟩
  unfold weight
  apply tsum_le_tsum
  intro k
  by_cases hk : k ∈ {i | p i} \ Iio (max n N)
  · have hl : max n N ≤ k := Nat.le_of_not_gt hk.2
    have hk' : k ∈ {i | p i} \ Iio n :=
      ⟨hk.1, not_lt.mpr ((le_max_left _ _).trans hl)⟩
    rw [indicator_of_mem hk, indicator_of_mem hk']
    exact ENNReal.coe_le_coe.mpr (hN k ((le_max_right _ _).trans hl))
  · rw [indicator_of_notMem hk]
    exact zero_le

variable {f : ℕ → ℕ}

/-- Uniformity is over every fiber, even when the reduction is not finite-to-one. -/
theorem summable_uniform_fiber_tail (ht : Tall (summableIdeal u))
    (hf : ∀ a : Set ℕ, (summableIdeal u).Small (· ∈ a) →
      (summableIdeal v).Small (· ∈ (f ⁻¹' a : Set ℕ)))
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ N : ℕ, ∀ j : ℕ, weight v ((f ⁻¹' {j}) \ Iio N) ≤ ε := by
  let bad := {j : ℕ | ε < weight v (f ⁻¹' {j})}
  have hbad : bad.Finite := by
    by_contra hi
    obtain ⟨a,ha,hai,has⟩ := ht bad hi
    obtain ⟨n,hn⟩ := summable_tail (hf a has) he
    obtain ⟨j,hj,hout⟩ := hai.exists_notMem_finite ((finite_lt_nat n).image f)
    have e : f ⁻¹' {j} ⊆ (f ⁻¹' a) \ Iio n := by
      intro k hk
      have eq : f k = j := hk
      exact ⟨show f k ∈ a from eq.symm ▸ hj, fun hm => hout ⟨k,hm,eq⟩⟩
    exact (ha hj : ε < weight v (f ⁻¹' {j})).not_ge
      (((weight_submeasure v).mono e).trans hn)
  obtain ⟨n,hn⟩ := summable_tail (hf bad (summable_finite u hbad)) he
  refine ⟨n, fun j => ?_⟩
  by_cases hj : j ∈ bad
  · refine le_trans ((weight_submeasure v).mono ?_) hn
    rintro k ⟨hk,hl⟩
    have eq : f k = j := hk
    exact ⟨show f k ∈ bad from eq.symm ▸ hj, hl⟩
  · exact ((weight_submeasure v).mono sdiff_subset).trans (le_of_not_gt hj)

/-- A single cutoff controls the pullback of every initial segment together
with a fixed small set. The cutoff may depend on the latter. -/
theorem summable_pullback_bound (ht : Tall (summableIdeal u))
    (hf : ∀ a : Set ℕ, (summableIdeal u).Small (· ∈ a) →
      (summableIdeal v).Small (· ∈ (f ⁻¹' a : Set ℕ)))
    (hs : (summableIdeal u).Small (· ∈ s)) :
    ∃ N : ℕ, ∀ p : ℕ, weight v ((f ⁻¹' (Iio p ∪ s)) \ Iio N) ≤ (p : ℝ≥0∞) + 1 := by
  obtain ⟨m,hm⟩ := summable_uniform_fiber_tail ht hf zero_lt_one
  obtain ⟨n,hn⟩ := summable_tail (hf s hs) zero_lt_one
  let F (j : ℕ) := (f ⁻¹' {j}) \ Iio m
  refine ⟨max m n, fun p => ?_⟩
  have hu : weight v (⋃ j ∈ Finset.range p, F j) ≤ (p : ℝ≥0∞) := by
    refine ((weight_submeasure v).finset_union F _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range p, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hm j
      _ = _ := by simp
  refine le_trans ?_ (add_le_add hu hn)
  refine le_trans ?_ ((weight_submeasure v).union _ _)
  apply (weight_submeasure v).mono
  rintro k ⟨hk,hl⟩
  have hle : max m n ≤ k := Nat.le_of_not_gt hl
  rcases (show f k ∈ Iio p ∪ s from hk) with h|h
  · exact Or.inl (mem_iUnion₂.mpr
      ⟨f k,Finset.mem_range.mpr h,rfl,not_lt.mpr ((le_max_left _ _).trans hle)⟩)
  · exact Or.inr ⟨h,not_lt.mpr ((le_max_right _ _).trans hle)⟩

end InfinitaryCombinatorics.SetIdeal
