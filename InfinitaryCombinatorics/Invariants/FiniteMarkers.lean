import InfinitaryCombinatorics.Invariants.SelectionFusion
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# Ordered markers and simultaneous comparisons

Use the existing bounds 𝔱 ≤ 𝔥 ≤ 𝔟 to position the rows on one sequence
of finite linear orders and to decide a family of comparisons.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

namespace FiniteSelection

variable {I : Type} {s : Set ℕ}

/-- An infinite refinement deciding every test modulo finite. -/
theorem decide_tests (hi : #I < towerNumber) (hs : s.Infinite) (P : I → ℕ → Prop) :
    ∃ t : Set ℕ, t.Infinite ∧ AlmostSubset t s ∧
      ∀ i, (∀ᶠ n in along t, P i n) ∨ ∀ᶠ n in along t, ¬ P i n := by
  let D := fun i => decision {n | P i n}
  obtain ⟨t,ht,ts,h⟩ := (distributes_iff _).mpr tower_bounds.2 (range D)
    (mk_range_le.trans_lt hi) (forall_mem_range.mpr (fun i => decision_dense _)) s hs
  refine ⟨t,ht,almostSubset_of_subset ts,fun i => ?_⟩
  by_cases a : (t ∩ {n | P i n}).Infinite
  · exact Or.inl (along_iff.mpr (Set.not_infinite.mp fun b => (h _ (mem_range_self i)).2 ⟨a,b⟩))
  right
  apply along_iff.mpr
  apply (Set.not_infinite.mp a).subset
  exact fun _ hn => ⟨hn.1,not_not.mp hn.2⟩

private theorem bounded (hi : #I < towerNumber) (f : I → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ i, ∀ᶠ n in atTop, f i n ≤ g n := by
  have h : #(range f) < Relational.bounding EventuallyLE :=
    mk_range_le.trans_lt (hi.trans_le (tower_bounds.2.trans distributivity_le_bounding))
  obtain ⟨g,hg⟩ := Relational.bounded_small h
  exact ⟨g,fun i => eventually_atTop.mpr (hg _ (mem_range_self i))⟩

/-- The i-th marker is eventually below the j-th for every i < j.
The width can grow arbitrarily fast and is chosen before the tables. -/
theorem markers [LinearOrder I] [WellFoundedLT I] (hi : #I < towerNumber) :
    ∃ N : ℕ → ℕ, ∃ a : I → ∀ n, Fin (N n + 1),
      ∀ i j, i < j → ∀ᶠ n in atTop, a i n < a j n := by
  let Q := fun (_ : I) (_ : ℕ → ℕ) => True
  let R := fun (_ _ : I) (f g : ℕ → ℕ) => ∀ᶠ n in atTop, f n < g n
  have step (i : I) (v : Iio i → ℕ → ℕ) : ∃ g, Q i g ∧ ∀ j : Iio i, R j i (v j) g := by
    obtain ⟨g,hg⟩ := bounded ((mk_set_le (Iio i)).trans_lt hi) v
    exact ⟨fun n => g n + 1,trivial,fun j => (hg j).mono fun _ h => Nat.lt_succ_of_le h⟩
  obtain ⟨f,_,lt⟩ := build_family Q R (fun i v _ _ => step i v)
  obtain ⟨N,le⟩ := bounded hi f
  refine ⟨N,fun i n => ⟨min (f i n) (N n),Nat.lt_succ_of_le (min_le_right _ _)⟩,?_⟩
  intro i j h
  apply ((lt i j h).and (le j)).mono
  intro n hn
  change min (f i n) (N n) < min (f j n) (N n)
  rw [min_eq_left hn.2]
  exact (min_le_left _ _).trans_lt hn.1

end FiniteSelection
end InfinitaryCombinatorics.Invariants
