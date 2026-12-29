import InfinitaryCombinatorics.MAD.BlockWidth
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.SuccPred.ENat

/-!
# Bounded width on arbitrary blocks

Testing all finite initial segments of each block preserves every
numerical width bound, even if the blocks overlap or are infinite.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- Enumerate the finite truncations of all blocks by a single natural number. -/
def widthTruncations (C : ℕ → Set ℕ) (n : ℕ) : Set ℕ :=
  C n.unpair.1 ∩ Iic n.unpair.2

@[simp] theorem widthTruncations_pair (C : ℕ → Set ℕ) (i j : ℕ) :
    widthTruncations C (Nat.pair i j) = C i ∩ Iic j := by
  simp [widthTruncations]

theorem widthTruncations_finite (C : ℕ → Set ℕ) (n : ℕ) :
    (widthTruncations C n).Finite :=
  (finite_Iic n.unpair.2).subset inter_subset_right

/-- A violation of the bound on a block has a witness of size r + 1
inside a single finite truncation of that block. -/
theorem widthTruncations_bound_iff (C : ℕ → Set ℕ) (s : Set ℕ) (r : ℕ) :
    (∀ n, (s ∩ widthTruncations C n).encard ≤ (r : ENat)) ↔
      ∀ i, (s ∩ C i).encard ≤ (r : ENat) := by
  constructor
  · intro h i
    apply le_of_not_gt
    intro high
    rw [← ENat.natCast_add_one_le_iff,← Nat.cast_succ] at high
    obtain ⟨F,sub,card⟩ := exists_subset_encard_eq high
    obtain ⟨j,hj⟩ := (finite_of_encard_eq_coe card).bddAbove
    have inc : F ⊆ s ∩ widthTruncations C (Nat.pair i j) := by
      rw [widthTruncations_pair]
      exact fun _ m => ⟨(sub m).1,(sub m).2,hj m⟩
    have bad := (encard_le_encard inc).trans (h (Nat.pair i j))
    rw [card,Nat.cast_le] at bad
    exact Nat.not_succ_le_self r bad
  intro h n
  have inc : s ∩ widthTruncations C n ⊆ s ∩ C n.unpair.1 :=
    fun _ m => ⟨m.1,m.2.1⟩
  exact (encard_le_encard inc).trans (h n.unpair.1)

theorem blockWidth_widthTruncations (C : ℕ → Set ℕ) :
    blockWidth (widthTruncations C) = blockWidth C := by
  apply PcfProject.Ideal.ext
  intro p
  exact exists_congr fun r => widthTruncations_bound_iff C {i | p i} r

theorem blockWidth_fsigma_any (C : ℕ → Set ℕ) : FSigma (blockWidth C) := by
  rw [← blockWidth_widthTruncations C]
  exact blockWidth_fsigma (widthTruncations_finite C)

end InfinitaryCombinatorics.SetIdeal
