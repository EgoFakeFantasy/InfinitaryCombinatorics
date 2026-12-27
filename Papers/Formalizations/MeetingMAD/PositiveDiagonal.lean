import Formalizations.MeetingMAD.SquareIdeal

namespace Formalizations.MeetingMAD

open Set
universe u
variable {α : Type u}

def RowPositive (good : ℕ → ℕ → Set α → Prop) (A : Bank α) : Prop :=
  ∀ K N : ℕ, ∃ n ≥ N, good K n (A n)

/-- A positive pseudointersection by actual finite-block selection. Each
selected row lies beyond the finitely many previously required errors. -/
theorem rowPositive_diagonal (good : ℕ → ℕ → Set α → Prop)
    (hg : ∀ K L n A, K ≤ L → good L n A → good K n A)
    (A : ℕ → Bank α) (hp : ∀ j, RowPositive good (A j))
    (hsub : ∀ i j, i ≤ j → TailSubset (A j) (A i)) :
    ∃ T, (∀ n, T n ⊆ A 0 n) ∧ RowPositive good T ∧ ∀ j, TailSubset T (A j) := by
  classical
  have hN (j : ℕ) : ∃ M, ∀ n ≥ M, ∀ i ≤ j, A j n ⊆ A i n := by
    have hlocal : ∀ i, ∃ M, ∀ n ≥ M, i ≤ j → A j n ⊆ A i n := by
      intro i
      by_cases h : i ≤ j
      · obtain ⟨M,hM⟩ := hsub i j h
        exact ⟨M,fun n hn _ => hM n hn⟩
      · exact ⟨0,fun _ _ hi => (h hi).elim⟩
    obtain ⟨M,hM⟩ := finite_tail_bounds _ hlocal j
    exact ⟨M,fun n hn i hi => hM n hn i hi hi⟩
  choose M hM using hN
  have hpick (j N : ℕ) : ∃ n ≥ max (M j) N, good j n (A j n) :=
    hp j j (max (M j) N)
  choose row hrow hgood using hpick
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun j v => row (j+1) (v+1))
  let arg : ℕ → ℕ := fun j => match j with
    | 0 => 0
    | i+1 => idx i+1
  have hidx (j : ℕ) : idx j = row j (arg j) := by cases j <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun j => by
    rw [hidx (j+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (hrow _ _)))
  let T : Bank α := fun n =>
    @dite (Set α) (∃ j : ℕ, idx j = n) (Classical.propDecidable _)
      (fun h => A (Classical.choose h) n) (fun _ => ∅)
  have hT (j : ℕ) : T (idx j) = A j (idx j) := by
    have h : ∃ i, idx i = idx j := ⟨j,rfl⟩
    have he : Classical.choose h = j := hstrict.injective (Classical.choose_spec h)
    simp [T,h,he]
  have hlate (j : ℕ) : M j ≤ idx j := by
    rw [hidx]
    exact le_trans (le_max_left _ _) (hrow _ _)
  refine ⟨T,?_,?_,?_⟩
  · intro n
    rcases Classical.em (∃ j, idx j = n) with h | h
    · obtain ⟨j,rfl⟩ := h
      rw [hT]
      exact hM j _ (hlate j) 0 (Nat.zero_le _)
    · simp [T,h]
  · intro K N
    let j := max K N
    refine ⟨idx j,(le_max_right _ _).trans (hstrict.id_le j),?_⟩
    rw [hT,hidx]
    exact hg K j _ _ (le_max_left _ _) (hgood j (arg j))
  · intro i
    refine ⟨idx i,fun n hn => ?_⟩
    rcases Classical.em (∃ j, idx j = n) with h | h
    · obtain ⟨j,rfl⟩ := h
      have hi : i ≤ j := by
        by_contra! hh
        exact not_lt_of_ge hn (hstrict hh)
      rw [hT]
      exact hM j _ (hlate j) i hi
    · simp [T,h]

theorem squarePositive_diagonal (A : ℕ → Bank BoxTuple)
    (hp : ∀ j, SquarePositive (A j))
    (hsub : ∀ i j, i ≤ j → TailSubset (A j) (A i)) :
    ∃ T, (∀ n, T n ⊆ A 0 n) ∧ SquarePositive T ∧ ∀ j, TailSubset T (A j) :=
  rowPositive_diagonal (fun K n A => ∃ k > K, HasSquare n k A)
    (fun K L n A h => fun ⟨k,hk,hs⟩ => ⟨k,lt_of_le_of_lt h hk,hs⟩) A hp hsub

theorem cliquePositive_diagonal (r : ℕ) (V : VertexBank) (A : ℕ → Bank (Finset ℕ))
    (hp : ∀ j, Positive (fun n => cliqueRank r (V n)) (A j))
    (hsub : ∀ i j, i ≤ j → TailSubset (A j) (A i)) :
    ∃ T, (∀ n, T n ⊆ A 0 n) ∧ Positive (fun n => cliqueRank r (V n)) T ∧
      ∀ j, TailSubset T (A j) :=
  rowPositive_diagonal (fun K n A => K < cliqueRank r (V n) A)
    (fun _ _ _ _ h h' => lt_of_le_of_lt h h') A hp hsub

/-- The actual square ideal has positive pseudointersections for countable
descending positive sets modulo finite. -/
theorem actual_square_positive_diagonal (A : ℕ → Set SquarePoint)
    (hp : ∀ j, ¬squareIdeal.Small (fun x => x ∈ A j))
    (hsub : ∀ i j, i ≤ j → (A j \ A i).Finite) :
    ∃ T ⊆ A 0, ¬squareIdeal.Small (fun x => x ∈ T) ∧
      ∀ j, (T \ A j).Finite := by
  have htr : ∀ i j, i ≤ j → TailSubset (trace SquareDomain (A j)) (trace SquareDomain (A i)) :=
    fun i j hij => (tailSubset_trace_iff squareDomain_finite _ _).2 (hsub i j hij)
  obtain ⟨T,hT,hpT,hsubT⟩ := squarePositive_diagonal _ (fun j =>
    (squarePositive_iff_not_small _).2 (hp j)) htr
  let S := assemble SquareDomain T
  have hEq : trace SquareDomain S = T := trace_assemble
    (fun n => (hT n).trans (trace_admissible SquareDomain (A 0) n))
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    exact (hT p.val.1 hp).choose_spec
  · change ¬SquareSmall (trace SquareDomain S)
    rw [hEq]
    exact (squarePositive_iff_not_small _).1 hpT
  · intro j
    apply (tailSubset_trace_iff squareDomain_finite S (A j)).1
    rw [hEq]
    exact hsubT j

/-- Actual hereditary escape is closed under a countable union of
internally directed square-small guard chunks. -/
theorem square_countable_chunk_escape (R : Set SquarePoint)
    (hR : ¬squareIdeal.Small (fun x => x ∈ R))
    (F : ℕ → Set (Set SquarePoint)) (hF : ∀ j, ActualDirected (F j))
    (hs : ∀ j A, A ∈ F j → squareIdeal.Small (fun x => x ∈ A)) :
    ∃ T ⊆ R, ¬squareIdeal.Small (fun x => x ∈ T) ∧
      ∀ j A, A ∈ F j → (T ∩ A).Finite := by
  classical
  let S := {U : Set SquarePoint // ¬squareIdeal.Small (fun x => x ∈ U)}
  have step (j : ℕ) (U : S) :
      ∃ V : S, V.val ⊆ U.val ∧ ∀ A ∈ F j, (V.val ∩ A).Finite := by
    obtain ⟨V,hV,hp,hdis⟩ := actual_square_robust_escape U.val U.property (F j) (hF j) (hs j)
    exact ⟨⟨V,hp⟩,hV,hdis⟩
  choose next hnext hdis using step
  let chain : ℕ → S := Nat.rec ⟨R,hR⟩ (fun j U => next j U)
  let A : ℕ → Set SquarePoint := fun j => (chain j).val
  have hanti : Antitone A := antitone_nat_of_succ_le (fun j => hnext j (chain j))
  obtain ⟨T,hT,hp,hsub⟩ := actual_square_positive_diagonal A
    (fun j => (chain j).property)
    (fun i j hij => by rw [Set.diff_eq_empty.mpr (hanti hij)]; exact finite_empty)
  refine ⟨T,hT,hp,?_⟩
  intro j B hB
  have hi := hdis j (chain j) B hB
  apply (hi.union (hsub (j+1))).subset
  intro x hx
  by_cases h : x ∈ A (j+1)
  · exact Or.inl ⟨h,hx.2⟩
  · exact Or.inr ⟨hx.1,h⟩

end Formalizations.MeetingMAD