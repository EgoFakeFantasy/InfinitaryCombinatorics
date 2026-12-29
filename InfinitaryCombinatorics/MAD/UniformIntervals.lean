import InfinitaryCombinatorics.Invariants.BoundingScale
import Mathlib.Order.Interval.Set.Nat

/-!
# Uniform intervals for an unbounded family

A bound on the number of hits in every late interval bounds the count
below each later endpoint. One comparison function for an infinite set
can therefore rule out every fixed bound and every exceptional prefix.
-/

namespace InfinitaryCombinatorics.Invariants
open Set

private theorem prefix_count_of_interval_bound {X : Set ℕ} {q h : ℕ → ℕ} {r N : ℕ}
    (bound : ∀ n ≥ N, (X ∩ Ico (q n) (q (n+1))).ncard ≤ r * h n)
    (m : ℕ) (hm : N ≤ m) :
    (X ∩ Iio (q m)).ncard ≤
      (X ∩ Iio (q N)).ncard + r * ∑ j ∈ Finset.range m, h j := by
  induction m, hm using Nat.le_induction with
  | base => exact Nat.le_add_right _ _
  | succ m hm ih =>
    have inc : X ∩ Iio (q (m+1)) ⊆ (X ∩ Iio (q m)) ∪ (X ∩ Ico (q m) (q (m+1))) := by
      intro x hx
      rcases lt_or_ge x (q m) with lt | ge
      · exact Or.inl ⟨hx.1,lt⟩
      exact Or.inr ⟨hx.1,ge,hx.2⟩
    have fin : ((X ∩ Iio (q m)) ∪ (X ∩ Ico (q m) (q (m+1)))).Finite :=
      ((finite_Iio (q m)).subset inter_subset_right).union
        ((finite_Ico (q m) (q (m+1))).subset inter_subset_right)
    rw [Finset.sum_range_succ,Nat.mul_add,← Nat.add_assoc]
    exact (ncard_le_ncard inc fin).trans ((ncard_union_le _ _).trans
      (Nat.add_le_add ih (bound m hm)))

/-- One partition works simultaneously for all ratios and all starting
indices once the infinite set is fixed. -/
theorem uniform_unbounded_intervals (h : ℕ → ℕ) (pos : ∀ n, 0 < h n) :
    ∃ q : boundingNumber.ord.ToType → ℕ → ℕ,
      (∀ i, q i 0 = 0 ∧ StrictMono (q i) ∧
        ∀ n : ℕ, (n+1)^2 * h n ≤ q i (n+1) - q i n) ∧
      ∀ X : Set ℕ, X.Infinite → ∃ i, ∀ r N : ℕ, ∃ n ≥ N,
        r * h n < (X ∩ Ico (q i n) (q i (n+1))).ncard := by
  obtain ⟨f,_,_,unbounded⟩ := increasing_unbounded_family
  let q (i : boundingNumber.ord.ToType) : ℕ → ℕ :=
    Nat.rec 0 fun n t => t + ((n+1)^2 * h n + f i n)
  have step (i n) : q i (n+1) = q i n + ((n+1)^2 * h n + f i n) := rfl
  refine ⟨q,fun i => ⟨rfl,?_,?_⟩,?_⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    rw [step]
    have high : 0 < (n+1)^2 * h n := mul_pos (pow_pos (Nat.succ_pos n) 2) (pos n)
    exact Nat.lt_add_of_pos_right (high.trans_le (Nat.le_add_right _ _))
  · intro n
    rw [step,Nat.add_sub_cancel_left]
    exact Nat.le_add_right _ _
  intro X inf
  let cap (n : ℕ) := n + n * ∑ j ∈ Finset.range (n+1), h j
  have enough (n : ℕ) : ∃ b : ℕ, ∀ m > b, cap n < (X ∩ Iio m).ncard := by
    obtain ⟨F,sub,fin,num⟩ := inf.exists_subset_ncard_eq (cap n + 1)
    obtain ⟨b,hb⟩ := fin.bddAbove
    refine ⟨b,fun m hm => ?_⟩
    have inc : F ⊆ X ∩ Iio m := fun _ hx => ⟨sub hx,(hb hx).trans_lt hm⟩
    exact num.ge.trans (ncard_le_ncard inc ((finite_Iio m).subset inter_subset_right))
  choose g large using enough
  obtain ⟨i,hi⟩ := unbounded g
  refine ⟨i,fun r N => ?_⟩
  by_contra! bound
  obtain ⟨n,hn,late⟩ := hi.exists_gt (max N (max r (X ∩ Iio (q i N)).ncard))
  obtain ⟨past,rest⟩ := max_le_iff.mp late.le
  obtain ⟨hr,hc⟩ := max_le_iff.mp rest
  have above : f i n ≤ q i (n+1) := by
    rw [step]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have many := large n (q i (n+1)) ((show g n < f i n from hn).trans_le above)
  exact many.not_ge ((prefix_count_of_interval_bound bound (n+1) (past.trans (Nat.le_succ n))).trans
    (Nat.add_le_add hc (Nat.mul_le_mul_right _ hr)))

end InfinitaryCombinatorics.Invariants
