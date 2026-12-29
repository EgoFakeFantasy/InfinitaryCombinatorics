import InfinitaryCombinatorics.MAD.BlockWidth
import InfinitaryCombinatorics.Filters.Classes
import Mathlib.Data.Nat.Find

/-!
# Uniform width loss along a decreasing sequence

The width bound is uniform over all later stages, but the starting
block may depend on the stage. Local finiteness lets us absorb each
finite error into a finite initial segment of blocks. Points outside
all blocks are invisible to the width tests.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- From one stage on, all subsequent losses have the same eventual
bound on their intersections with individual blocks. -/
def WidthLoss (A C : ℕ → Set ℕ) (T : Set ℕ) : Prop :=
  ∃ n r : ℕ, ∀ m ≥ n, ∃ N : ℕ, ∀ k ≥ N,
    (((T ∩ A n) \ A m) ∩ C k : Set ℕ).encard ≤ r

/-- A finite-error pseudointersection captures one trace modulo bounded
width exactly when the later losses satisfy a uniform eventual bound.
The blocks can overlap and need not cover the trace. -/
theorem widthLoss_iff {A C : ℕ → Set ℕ} {T : Set ℕ} (ha : Antitone A)
    (hc : ∀ k, (C k).Finite) (hl : ∀ i, {k | i ∈ C k}.Finite) :
    WidthLoss A C T ↔ ∃ D ⊆ T, (∀ m, AlmostSubset D (A m)) ∧
      ∃ n, AlmostIncluded (blockWidth C) (T ∩ A n) D := by
  classical
  constructor
  · rintro ⟨n,r,loss⟩
    let ok (k m : ℕ) : Prop := (((T ∩ A n) \ A m) ∩ C k : Set ℕ).encard ≤ r
    let f (k : ℕ) := Nat.findGreatest (ok k) k
    have fits (k) : ok k (f k) := by
      apply Nat.findGreatest_spec (P := ok k) (Nat.zero_le k)
      have empty : (T ∩ A n) \ A 0 = ∅ :=
        eq_empty_of_forall_notMem fun _ hi => hi.2 (ha (Nat.zero_le n) hi.1.2)
      simp [ok,empty]
    have late (m : ℕ) : ∃ M : ℕ, ∀ k ≥ M, m ≤ f k := by
      obtain ⟨N,bound⟩ := loss (max n m) (le_max_left _ _)
      refine ⟨max (max n m) N,fun k hk => ?_⟩
      exact (le_max_right n m).trans (Nat.le_findGreatest (P := ok k)
        ((le_max_left _ _).trans hk) (bound k ((le_max_right _ _).trans hk)))
    let D := ⋃ k, (T ∩ A (f k)) ∩ C k
    refine ⟨D,iUnion_subset (fun _ => inter_subset_left.trans inter_subset_left),?_,n,r,?_⟩
    · intro m
      obtain ⟨M,high⟩ := late m
      apply ((finite_Iio M).biUnion fun k _ => hc k).subset
      rintro i ⟨hi,out⟩
      obtain ⟨k,hk⟩ := mem_iUnion.mp hi
      have lt : k < M := lt_of_not_ge fun le => out (ha (high k le) hk.1.2)
      exact mem_iUnion₂.mpr ⟨k,lt,hk.2⟩
    intro k
    refine (encard_le_encard ?_).trans (fits k)
    rintro i ⟨⟨hi,out⟩,block⟩
    exact ⟨⟨hi,fun h => out (mem_iUnion.mpr ⟨k,⟨hi.1,h⟩,block⟩)⟩,block⟩
  rintro ⟨D,_,almost,n,r,bound⟩
  refine ⟨n,r,fun m _ => ?_⟩
  have fin : (⋃ i ∈ D \ A m, {k | i ∈ C k}).Finite :=
    (almost m).biUnion fun i _ => hl i
  obtain ⟨N,upper⟩ := fin.bddAbove
  refine ⟨N+1,fun k hk => (encard_le_encard ?_).trans (bound k)⟩
  rintro i ⟨⟨hi,out⟩,block⟩
  refine ⟨⟨hi,fun h => ?_⟩,block⟩
  exact (not_le_of_gt (show N < k from hk))
    (upper (mem_iUnion₂.mpr ⟨i,⟨h,out⟩,block⟩))

end InfinitaryCombinatorics.SetIdeal
