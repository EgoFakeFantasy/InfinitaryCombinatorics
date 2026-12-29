import InfinitaryCombinatorics.MAD.WeightSummableInterval
import InfinitaryCombinatorics.MAD.WeightDegree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One open Katětov interval containing the weighted-width spectrum

Both summable endpoints are independent of the code. The smaller
endpoint comes from the least allowance. The larger one comes from
the common partition. Every weighted code lies strictly between them.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set
open scoped ENNReal NNReal

theorem length_pos (n : ℕ) : 0 < (rows n).ncard := by
  rw [len]
  exact mul_pos (scale_pos n) (scale_pos _)

theorem pow_le_scale (n : ℕ) : 2 ^ n ≤ scale n := by
  induction n with
  | zero => exact le_of_eq (by rw [scale,pow_zero])
  | succ n ih =>
    rw [pow_succ',scale]
    exact Nat.mul_le_mul (by omega) ih

theorem sum_relative (s : Set ℕ) :
    (∑' n, (allowance s n : ℝ≥0∞) / (rows n).ncard) ≠ ∞ := by
  have bound (n : ℕ) : (allowance s n : ℝ≥0∞) / (rows n).ncard ≤ (2⁻¹ : ℝ≥0∞)^n := by
    apply le_trans (b := (scale n : ℝ≥0∞)⁻¹)
    · rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (length_pos n).ne')
        (ENNReal.natCast_ne_top _),len,Nat.cast_mul,
        ENNReal.inv_mul_cancel_left (Nat.cast_ne_zero.mpr (scale_pos n).ne')
          (ENNReal.natCast_ne_top _)]
      exact Nat.cast_le.mpr (upper s n)
    rw [← ENNReal.inv_pow,ENNReal.inv_le_inv]
    exact_mod_cast pow_le_scale n
  have cap := tsum_le_tsum bound
  rw [ENNReal.tsum_geometric_two] at cap
  exact ne_top_of_le_ne_top (by simp) cap

/-- The lower and upper bounding rates never depend on the encoded set. -/
noncomputable def lowerRate := rowRate rows (allowance ∅)

noncomputable def upperRate := lengthRate rows

theorem summable_endpoints :
    Admissible (summableIdeal lowerRate) ∧ Tall (summableIdeal lowerRate) ∧
    Admissible (summableIdeal upperRate) ∧ Tall (summableIdeal upperRate) := by
  obtain ⟨lo,ltall,_,_,hi,htall,_⟩ :=
    strict_summable_bounds fin dis cover (pos ∅) length_pos (sum_relative ∅) (lim ∅)
  exact ⟨lo,ltall,hi,htall⟩

theorem strict_summable_interval (s : Set ℕ) :
    KatetovBlass (summableIdeal lowerRate) (ideal s) ∧
    ¬ Katetov (ideal s) (summableIdeal lowerRate) ∧
    KatetovBlass (ideal s) (summableIdeal upperRate) ∧
    ¬ Katetov (summableIdeal upperRate) (ideal s) := by
  have inc := (comparisons ∅ s).2.1.mp (by simp [AlmostSubset])
  have lo : KatetovBlass (summableIdeal lowerRate) (ideal ∅) :=
    ⟨id,fun _ hs => hs,fun _ hs => summable_le fin dis (pos ∅) _ hs⟩
  have hi : KatetovBlass (ideal s) (summableIdeal upperRate) :=
    ⟨id,fun _ hs => hs,fun _ hs => le_summable fin dis cover length_pos (sum_relative s) _ hs⟩
  exact ⟨lo.trans inc,fun rev => not_katetov_rowRate fin dis (pos ∅) (properties ∅).1.1
    (inc.katetov.trans rev),hi,not_katetov_lengthRate fin dis cover (pos s)
      length_pos (sum_relative s)⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
