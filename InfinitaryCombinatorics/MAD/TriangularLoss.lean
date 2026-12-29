import InfinitaryCombinatorics.MAD.WidthLoss
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Interval.Set.Nat

/-!
# A decreasing sequence with unbounded width losses

Block k contains columns 0 through k. Every fixed initial segment of
columns has bounded width. The loss between two tails grows without
bound as the later endpoint varies.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set

/-- The kth finite row of the triangle. -/
def C (k : ℕ) : Set ℕ := Nat.pair k '' Iic k

/-- The tail beginning at column n. -/
def A (n : ℕ) : Set ℕ := {i | n ≤ i.unpair.2}

private theorem pair_inj (k : ℕ) : Function.Injective (Nat.pair k) :=
  fun _ _ h => (Nat.pair_eq_pair.mp h).2

private theorem pair_mem (n k j : ℕ) : Nat.pair k j ∈ A n ↔ n ≤ j := by
  simp [A]

theorem finite (k : ℕ) : (C k).Finite := (finite_Iic k).image _

theorem disjoint : Pairwise (fun k l => Disjoint (C k) (C l)) := by
  intro k l ne
  apply disjoint_left.mpr
  rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
  exact ne (Nat.pair_eq_pair.mp eq).1.symm

theorem locallyFinite (i : ℕ) : {k | i ∈ C k}.Finite := by
  apply (finite_singleton i.unpair.1).subset
  rintro k ⟨j,_,rfl⟩
  simp

theorem proper : (blockWidth C).IsProper := by
  refine blockWidth_proper_iff.mpr fun k => ⟨k,?_⟩
  rw [C,(pair_inj k).encard_image,← (finite_Iic k).cast_ncard_eq,ncard_Iic_nat,Nat.cast_lt]
  exact Nat.lt_succ_self k

theorem antitone : Antitone A := by
  intro n m h i hi
  exact h.trans hi

theorem compl_small (n : ℕ) : (blockWidth C).Small (· ∈ (A n)ᶜ) := by
  refine ⟨n,fun k => ?_⟩
  have sub : (A n)ᶜ ∩ C k ⊆ Nat.pair k '' Iio n := by
    rintro _ ⟨out,j,_,rfl⟩
    exact ⟨j,lt_of_not_ge (fun h => out ((pair_mem n k j).mpr h)),rfl⟩
  refine (encard_le_encard sub).trans_eq ?_
  rw [(pair_inj k).encard_image,← (finite_Iio n).cast_ncard_eq,ncard_Iio_nat]

/-- Beyond column m the entire lost interval is visible in each block. -/
theorem loss_eq (n m k : ℕ) (h : m ≤ k) :
    (((univ ∩ A n) \ A m) ∩ C k : Set ℕ).encard = ((m - n : ℕ) : ENat) := by
  have eq : ((univ ∩ A n) \ A m) ∩ C k = Nat.pair k '' Ico n m := by
    ext i
    constructor
    · rintro ⟨⟨⟨_,hn⟩,out⟩,j,_,rfl⟩
      exact ⟨j,⟨(pair_mem n k j).mp hn,lt_of_not_ge (fun l => out ((pair_mem m k j).mpr l))⟩,rfl⟩
    rintro ⟨j,⟨hn,hm⟩,rfl⟩
    exact ⟨⟨⟨mem_univ _,(pair_mem n k j).mpr hn⟩,
      fun hi => hm.not_ge ((pair_mem m k j).mp hi)⟩,j,hm.le.trans h,rfl⟩
  rw [eq,(pair_inj k).encard_image,← (finite_Ico n m).cast_ncard_eq,ncard_Ico_nat]

theorem not_widthLoss : ¬ WidthLoss A C univ := by
  rintro ⟨n,r,loss⟩
  obtain ⟨N,bound⟩ := loss (n + (r+1)) (Nat.le_add_right _ _)
  have small := bound (max N (n + (r+1))) (le_max_left _ _)
  rw [loss_eq _ _ _ (le_max_right _ _),Nat.add_sub_cancel_left,Nat.cast_le] at small
  exact Nat.not_succ_le_self r small

end InfinitaryCombinatorics.SetIdeal.Triangular
