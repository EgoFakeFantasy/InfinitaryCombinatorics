import InfinitaryCombinatorics.MAD.BlockSSCategory

/-!
# The bounded-width obstruction to bad block tests

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 67.
Each application of maximality removes at least one point from
every remaining row on an infinite set of indices.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set

variable {A : Set (Set ℕ)} {b : ℕ → Set ℕ}

private theorem capture_aux (ha : MAD A) (n : ℕ)
    (u : ℕ → Finset ℕ)
    (I : Set ℕ) (hi : I.Infinite) (bound : ∀ i ∈ I, (u i).card ≤ n) :
    ∃ c, InIdeal A c ∧ {i ∈ I | (u i : Set ℕ) ⊆ c}.Infinite := by
  classical
  induction n generalizing u I with
  | zero =>
    refine ⟨∅,inIdeal_of_finite A finite_empty,hi.mono fun i m => ⟨m,?_⟩⟩
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (bound i m))]
    simp
  | succ n ih =>
    let T := ⋃ i ∈ I, (u i : Set ℕ)
    by_cases e : T.Finite
    · exact ⟨T,inIdeal_of_finite _ e,hi.mono fun i m =>
        ⟨m,subset_iUnion₂_of_subset i m Subset.rfl⟩⟩
    obtain ⟨a,ma,g⟩ := ha.2 T e
    let J := {i ∈ I | ∃ x ∈ u i, x ∈ a}
    have hj : J.Infinite := by
      intro fin
      apply g
      apply (fin.biUnion fun i _ => (u i).finite_toSet).subset
      rintro x ⟨m,v⟩
      obtain ⟨i,k,l⟩ := mem_iUnion₂.mp m
      exact mem_iUnion₂.mpr ⟨i,⟨k,x,l,v⟩,l⟩
    let t (i) := (u i).filter (· ∉ a)
    have small (i) (m : i ∈ J) : (t i).card ≤ n := by
      have ss : t i ⊂ u i := by
        obtain ⟨x,k,l⟩ := m.2
        exact ⟨Finset.filter_subset _ _,fun e => (Finset.mem_filter.mp (e k)).2 l⟩
      exact Nat.le_of_lt_succ ((Finset.card_lt_card ss).trans_le (bound i m.1))
    obtain ⟨c,m,e⟩ := ih t J hj small
    refine ⟨c ∪ a,m.union (inIdeal_of_mem ma),?_⟩
    apply e.mono
    refine fun i l => ⟨l.1.1,?_⟩
    intro x k
    exact or_iff_not_imp_right.mpr fun p => l.2 (Finset.mem_filter.mpr ⟨k,p⟩)

/-- A version for any infinite subarray and a uniform upper bound. -/
theorem capture_bounded (ha : MAD A) (h : BlockSeq b)
    {I : Set ℕ} (hi : I.Infinite) {n : ℕ} (bound : ∀ i ∈ I, (b i).ncard ≤ n) :
    ∃ c, InIdeal A c ∧ {i ∈ I | b i ⊆ c}.Infinite := by
  let u i := (h.fin i).toFinset
  have eq (i) : (u i : Set ℕ) = b i := (h.fin i).coe_toFinset
  have small (i) (m : i ∈ I) : (u i).card ≤ n := by
    rw [show (u i).card = (b i).ncard from (Set.ncard_eq_toFinset_card _ (h.fin i)).symm]
    exact bound i m
  obtain ⟨c,m,k⟩ := capture_aux ha n u I hi small
  exact ⟨c,m,by simpa only [eq] using k⟩

/-- Lemma 67. 'Increasing' means tending to infinity; strict
monotonicity of the cardinalities is not asserted. -/
theorem NoCapture.width (e : NoCapture A b) (ha : MAD A) (h : BlockSeq b) (n : ℕ) :
    {i | (b i).ncard ≤ n}.Finite := by
  by_contra bad
  obtain ⟨c,m,k⟩ := capture_bounded ha h (I := {i | (b i).ncard ≤ n}) bad (n := n) (fun _ a => a)
  exact k ((e _ m).subset (fun _ l => l.2))

end InfinitaryCombinatorics.MADTheory
