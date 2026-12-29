import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.Invariants.Category
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find

/-!
# Countably many colors on every infinite subset of the naturals

A dominating family supplies interval partitions whose sufficiently
late intervals all meet a given infinite set. Assign each color to
infinitely many intervals. A second construction reads colors from
the columns of a nonmeagre family of Cantor reals.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

/-- A point between successive cut points receives the index of that interval. -/
private theorem interval_index {a : ℕ → ℕ} (inc : StrictMono a)
    {k x : ℕ} (lo : a k ≤ x) (hi : x < a (k+1)) :
    Nat.findGreatest (fun j => a j ≤ x) x = k := by
  have le := (inc.id_le k).trans lo
  have spec := Nat.findGreatest_spec (P := fun j => a j ≤ x) le lo
  exact le_antisymm (Nat.le_of_lt_succ (inc.lt_iff_lt.mp (spec.trans_lt hi)))
    (Nat.le_findGreatest (P := fun j => a j ≤ x) le lo)

/-- One coloring from the family realizes all colors infinitely often on S. -/
theorem countable_palette_dominating :
    ∃ D : Set (ℕ → ℕ), #D ≤ dominatingNumber ∧
      ∀ S : Set ℕ, S.Infinite → ∃ c ∈ D, ∀ i : ℕ, {j ∈ S | c j = i}.Infinite := by
  obtain ⟨F,dom,size⟩ := exists_minimum_dominating
  choose a inc _sub gap using fun f : ℕ → ℕ =>
    thin_gaps (infinite_univ : (Set.univ : Set ℕ).Infinite) f
  let c (f : ℕ → ℕ) (x : ℕ) := (Nat.findGreatest (fun j => a f j ≤ x) x).unpair.1
  refine ⟨c '' F,mk_image_le.trans_eq size,fun S hs => ?_⟩
  choose next mem lower using infinite_tail_point hs
  obtain ⟨f,hf,N,bound⟩ := dom next
  refine ⟨c f,mem_image_of_mem c hf,fun i fin => ?_⟩
  obtain ⟨m,upper⟩ := fin.bddAbove
  let k := Nat.pair i (max N (m+1))
  have large : max N (m+1) ≤ a f k :=
    (Nat.right_le_pair i _).trans ((inc f).id_le k)
  have hi : next (a f k) < a f (k+1) :=
    (bound _ ((le_max_left _ _).trans large)).trans_lt (gap f k)
  have color : c f (next (a f k)) = i := by
    unfold c
    rw [interval_index (inc f) (lower _) hi]
    exact congrArg Prod.fst (Nat.unpair_pair _ _)
  have le : next (a f k) ≤ m := upper ⟨mem _,color⟩
  exact Nat.not_succ_le_self m (((le_max_right _ _).trans large).trans ((lower _).trans le))

open Cichon SetIdeal

/-- A nonmeagre family also suffices. The first true bit in column j
codes the color of j. For each requested color, a moving window can
force that color at a point of S beyond the start of the window. -/
theorem countable_palette_non_category :
    ∃ D : Set (ℕ → ℕ), #D ≤ uniformity category ∧
      ∀ S : Set ℕ, S.Infinite → ∃ c ∈ D, ∀ i : ℕ, {j ∈ S | c j = i}.Infinite := by
  classical
  obtain ⟨F,pos,size⟩ := minimum_positive category_admissible.1
  let c (x : Real₂) (j : ℕ) :=
    if h : ∃ k, x (Nat.pair j k) = true then Nat.find h else 0
  refine ⟨c '' F,mk_image_le.trans_eq size,fun S hs => ?_⟩
  choose next mem lower using infinite_tail_point hs
  let stop (i n : ℕ) := Nat.pair (next n) i
  let pat (i n m : ℕ) := decide (m = stop i n)
  let bad (i : ℕ) := avoid (pat i) (stop i)
  have small (i : ℕ) : IsMeagre (bad i) := avoid_small (pat i) (stop i)
  obtain ⟨x,hx,ok⟩ : ∃ x ∈ F, x ∉ ⋃ i, bad i := by
    by_contra! cover
    exact pos (IsMeagre.mono (show F ⊆ ⋃ i, bad i from cover) (isMeagre_iUnion small))
  refine ⟨c x,mem_image_of_mem c hx,fun i fin => ?_⟩
  obtain ⟨m,upper⟩ := fin.bddAbove
  apply ok
  refine mem_iUnion.mpr ⟨i,m+1,fun n hn hit => ?_⟩
  have lo (j : ℕ) : n ≤ Nat.pair (next n) j := (lower n).trans (Nat.left_le_pair _ _)
  have one : x (Nat.pair (next n) i) = true := by
    rw [hit _ (lo i) le_rfl]
    simp [pat,stop]
  have ex : ∃ j, x (Nat.pair (next n) j) = true := ⟨i,one⟩
  have color : c x (next n) = i := by
    unfold c
    rw [dite_eq_left ex]
    refine le_antisymm (Nat.find_min' ex one) (le_of_not_gt fun lt => ?_)
    have early := Nat.pair_lt_pair_right (next n) lt
    have wrong := hit _ (lo (Nat.find ex)) early.le
    simp [Nat.find_spec ex,pat,stop,early.ne] at wrong
  have le : next n ≤ m := upper ⟨mem n,color⟩
  exact Nat.not_succ_le_self m (hn.trans ((lower n).trans le))

end InfinitaryCombinatorics.Invariants
