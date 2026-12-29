import InfinitaryCombinatorics.MAD.WeightedWidth
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Consecutive finite blocks for weighted width

Positive relative width is witnessed arbitrarily far out when each
block is finite and each weight is positive. Every prescribed list of
positive lengths yields a partition of the naturals by adjacent intervals.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal

namespace SetIdeal.weightedWidth

variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

/-- Discarding finitely many blocks does not affect unbounded width. -/
theorem positive_iff_often (fin : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n) (Y : Set ℕ) :
    Positive (weightedWidth C h) Y ↔
      ∀ r N : ℕ, ∃ n ≥ N, r * h n < (Y ∩ C n).ncard := by
  rw [positive_iff fin]
  constructor
  · intro large r N
    obtain ⟨b,hb⟩ := ((finite_Iio N).image (fun n => (Y ∩ C n).ncard)).bddAbove
    obtain ⟨n,hn⟩ := large (max r b)
    refine ⟨n,le_of_not_gt ?_,(Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hn⟩
    intro early
    have le : (Y ∩ C n).ncard ≤ b :=
      hb (mem_image_of_mem _ (show n ∈ Iio N from early))
    exact hn.not_ge (le.trans ((le_max_right r b).trans
      (Nat.le_mul_of_pos_right _ (pos n))))
  intro large r
  obtain ⟨n,_,hn⟩ := large r 0
  exact ⟨n,hn⟩

theorem admissible_of_growth (pos : ∀ n, 0 < h n)
    (room : ∀ n, (((n+1)^2 * h n : ℕ) : ENat) ≤ (C n).encard) :
    Admissible (weightedWidth C h) := by
  apply admissible pos
  rintro ⟨r,bound⟩
  have le : (univ ∩ C r).encard ≤ ((r * h r : ℕ) : ENat) := bound r
  rw [univ_inter] at le
  have lt : r < (r+1)^2 := by
    rw [sq]
    exact (Nat.lt_succ_self r).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
  exact (Nat.mul_lt_mul_of_pos_right lt (pos r)).not_ge
    (Nat.cast_le.mp ((room r).trans le))

end SetIdeal.weightedWidth

namespace MADTheory

/-- The left endpoint of row n. -/
def rowCut (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowCut l n + l n

/-- Adjacent half-open intervals with the prescribed lengths. -/
def rowBlocks (l : ℕ → ℕ) (n : ℕ) : Set ℕ := Ico (rowCut l n) (rowCut l (n+1))

variable {l h : ℕ → ℕ}

@[simp] theorem rowCut_zero (l : ℕ → ℕ) : rowCut l 0 = 0 := rfl

theorem rowCut_strict (pos : ∀ n, 0 < l n) : StrictMono (rowCut l) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.lt_add_of_pos_right (pos n)

@[simp] theorem rowCut_length (l : ℕ → ℕ) (n : ℕ) :
    rowCut l (n+1) - rowCut l n = l n := by
  rw [rowCut,Nat.add_sub_cancel_left]

theorem rowBlocks_finite (l : ℕ → ℕ) (n : ℕ) : (rowBlocks l n).Finite :=
  finite_Ico _ _

@[simp] theorem rowBlocks_ncard (l : ℕ → ℕ) (n : ℕ) : (rowBlocks l n).ncard = l n := by
  rw [rowBlocks,ncard_Ico_nat,rowCut_length]

@[simp] theorem rowBlocks_encard (l : ℕ → ℕ) (n : ℕ) :
    (rowBlocks l n).encard = (l n : ENat) := by
  rw [← (rowBlocks_finite l n).cast_ncard_eq,rowBlocks_ncard]

theorem rowBlocks_disjoint (pos : ∀ n, 0 < l n) :
    Pairwise (fun i j => Disjoint (rowBlocks l i) (rowBlocks l j)) :=
  (rowCut_strict pos).monotone.pairwise_disjoint_on_Ico_succ

theorem rowBlocks_cover (pos : ∀ n, 0 < l n) : (⋃ n, rowBlocks l n) = univ := by
  have ub : ¬ BddAbove (range (rowCut l)) := by
    rintro ⟨b,hb⟩
    exact (Nat.not_succ_le_self b)
      (((rowCut_strict pos).id_le (b+1)).trans (hb (mem_range_self _)))
  have eq : (⋃ n, rowBlocks l n) = Ici (0 : ℕ) :=
    iUnion_Ico_map_succ_eq_Ici (f := rowCut l) (fun n => Nat.zero_le _) ub
  exact eq.trans (eq_univ_iff_forall.mpr fun n => Nat.zero_le n)

theorem positive_row_lengths (pos : ∀ n, 0 < h n)
    (len : ∀ n, (n+1)^2 * h n ≤ l n) (n : ℕ) : 0 < l n :=
  (mul_pos (pow_pos (Nat.succ_pos n) 2) (pos n)).trans_le (len n)

/-- Every sufficiently large disjoint finite block system gives a tall
admissible Fσ ideal, whether or not its union is all of ℕ. -/
theorem weighted_blocks_ideal {C : ℕ → Set ℕ} (pos : ∀ n, 0 < h n)
    (fin : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (room : ∀ n, (n+1)^2 * h n ≤ (C n).ncard) :
    Admissible (weightedWidth C h) ∧ Tall (weightedWidth C h) ∧ FSigma (weightedWidth C h) := by
  refine ⟨weightedWidth.admissible_of_growth pos ?_,
    weightedWidth.tall fin (locallyFinite_of_disjoint dis) pos,weightedWidth.fsigma C h⟩
  intro n
  rw [← (fin n).cast_ncard_eq,Nat.cast_le]
  exact room n

theorem weighted_rowBlocks_ideal (pos : ∀ n, 0 < h n)
    (len : ∀ n, (n+1)^2 * h n ≤ l n) :
    Admissible (weightedWidth (rowBlocks l) h) ∧ Tall (weightedWidth (rowBlocks l) h) ∧
      FSigma (weightedWidth (rowBlocks l) h) := by
  apply weighted_blocks_ideal pos (rowBlocks_finite l)
    (rowBlocks_disjoint (positive_row_lengths pos len))
  simpa only [rowBlocks_ncard] using len

end MADTheory
end InfinitaryCombinatorics
