import InfinitaryCombinatorics.MAD.WeightDiagonal
import InfinitaryCombinatorics.MAD.WeightDegree

/-!
# A strict Katětov jump above each weighted code

On unmarked rows the preceding row capacities are negligible and the
later allowances are too large. The same happens at the middle row of
three consecutive marked rows, with both scales shifted by one.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set MADTheory
variable {s t : Set ℕ} {A : Set (Set ℕ)}

private theorem row_gap {j k : ℕ} (late : 2*k < j) :
    (scale j + 1) * k < scale (j+1) := by
  have small : scale j + 1 ≤ 2 * scale j := by have := scale_pos j; omega
  rw [scale]
  apply (Nat.mul_le_mul_right k small).trans_lt
  rw [mul_right_comm]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos j)

private theorem earlier_row {i j : ℕ} (early : i < j) :
    (rows i).ncard ≤ scale j * allowance s i := by
  rw [len,mul_comm (scale i)]
  exact Nat.mul_le_mul (scale_mono.monotone (show i+1 ≤ j from early)) (lower s i)

/-- Any target with infinitely many unmarked rows is excluded, irrespective
of the source code or the size of its maximal family. -/
theorem not_katetov_generated_of_infinite_compl (ha : MaximalMod (ideal s) A)
    (many : (tᶜ).Infinite) : ¬ Katetov (generatedMod (ideal s) A) (ideal t) := by
  refine not_katetov_generated_of_diagonal (g := allowance t) fin dis (pos s) fin ha
    fun k => ?_
  obtain ⟨j,out,late⟩ := many.exists_gt (2*k)
  have eq : allowance t j = scale j := by simp [allowance,show j ∉ t from out]
  refine ⟨j,scale j,eq.trans_le (lower s j),?_,fun i ne low => ?_⟩
  · rw [eq,len,← mul_assoc,mul_comm (scale j)]
    exact Nat.mul_lt_mul_of_pos_right (row_gap late) (scale_pos j)
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact earlier_row lt
  rw [eq] at low
  have gap : k * scale j < scale (j+1) := by
    rw [scale]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos j)
  have le := scale_mono.monotone (show j+1 ≤ i from gt)
  exact (gap.not_ge ((le.trans (lower s i)).trans low)).elim

/-- Infinitely many marked triples already exclude every target code. -/
theorem not_katetov_generated_of_triples (ha : MaximalMod (ideal s) A)
    (many : {n | n ∈ s ∧ n+1 ∈ s ∧ n+2 ∈ s}.Infinite) (t : Set ℕ) :
    ¬ Katetov (generatedMod (ideal s) A) (ideal t) := by
  refine not_katetov_generated_of_diagonal (g := allowance t) fin dis (pos s) fin ha
    fun k => ?_
  obtain ⟨n,⟨left,mid,right⟩,late⟩ := many.exists_gt (2*k)
  have eq : allowance s (n+1) = scale (n+2) := by simp [allowance,mid]
  have low : allowance t (n+1) ≤ scale (n+2) := upper _ _
  refine ⟨n+1,scale n,low.trans_eq eq.symm,?_,fun i ne small => ?_⟩
  · rw [len,← mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right (row_gap late) (pos t (n+1))).trans_le
      (Nat.mul_le_mul_left _ low)
  rcases lt_trichotomy i n with lt | same | gt
  · exact earlier_row lt
  · subst i
    rw [len,show allowance s n = scale (n+1) by simp [allowance,left]]
  have lower_bound : scale (n+3) ≤ allowance s i := by
    rcases eq_or_ne i (n+2) with eq | diff
    · subst i
      exact le_of_eq (by simp [allowance,right])
    exact (scale_mono.monotone (show n+3 ≤ i by omega)).trans (lower s i)
  have gap : k * scale (n+2) < scale (n+3) := by
    change k * scale (n+2) < scale ((n+2)+1)
    rw [show scale ((n+2)+1) = ((n+2)+2) * scale (n+2) from rfl]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos (n+2))
  exact (gap.not_ge (lower_bound.trans (small.trans (Nat.mul_le_mul_left _ low)))).elim

theorem not_katetov_generated (ha : MaximalMod (ideal s) A) :
    ¬ Katetov (generatedMod (ideal s) A) (ideal s) := by
  rcases (sᶜ).finite_or_infinite with few | many
  · obtain ⟨N,cap⟩ := few.bddAbove
    have late (i : ℕ) (hi : N < i) : i ∈ s := by_contra fun out =>
      hi.not_ge (cap (show i ∈ sᶜ from out))
    refine not_katetov_generated_of_triples ha (infinite_of_forall_exists_gt fun k => ?_) s
    exact ⟨N+k+1,⟨late _ (by omega),late _ (by omega),late _ (by omega)⟩,by omega⟩
  exact not_katetov_generated_of_infinite_compl ha many

theorem not_katetov_generated_of_almostSubset (ha : MaximalMod (ideal s) A)
    (sub : AlmostSubset t s) : ¬ Katetov (generatedMod (ideal s) A) (ideal t) :=
  fun map => not_katetov_generated ha (map.trans ((comparisons t s).2.2.mp sub))

theorem strict_generated (ha : MaximalMod (ideal s) A) :
    KatetovBlass (ideal s) (generatedMod (ideal s) A) ∧
    ¬ Katetov (generatedMod (ideal s) A) (ideal s) :=
  ⟨⟨id,fun _ hs => hs,fun _ hs => le_generatedMod _ _ _ hs⟩,not_katetov_generated ha⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
