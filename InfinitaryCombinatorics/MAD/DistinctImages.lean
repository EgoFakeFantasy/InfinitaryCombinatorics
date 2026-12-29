import InfinitaryCombinatorics.MAD.ImageThinning

/-!
# Disjoint images with eventual row hits

For each member discard the fibres of its image shared with earlier
members. Only finitely many points are lost, and local finiteness
confines every loss to finitely many rows.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem disjoint_image_thinning {p : ℕ → ℕ} {C : ℕ → Set ℕ}
    {Y D : Set ℕ} {A : ℕ → Set ℕ}
    (hp : FiniteToOne p) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (orth : ∀ i j, i ≠ j → (p '' A i ∩ p '' A j).Finite)
    (grow : ∀ i, grows C (Y ∩ A i) D) :
    ∃ B : ℕ → Set ℕ, (∀ i, B i ⊆ Y ∩ A i) ∧
      Pairwise (fun i j => Disjoint (p '' B i) (p '' B j)) ∧
      ∀ i, {n ∈ D | ¬ (B i ∩ C n).Nonempty}.Finite := by
  let shared (j : ℕ) := ⋃ i ∈ Iio j, p '' A i ∩ p '' A j
  have fin (j) : (shared j).Finite :=
    (finite_Iio j).biUnion fun i hi => orth i j (mem_Iio.mp hi).ne
  let B (j : ℕ) := (Y ∩ A j) \ p ⁻¹' shared j
  have sub (i) : B i ⊆ A i := fun _ h => h.1.2
  have apart {i j : ℕ} (lt : i < j) : Disjoint (p '' B i) (p '' B j) := by
    apply disjoint_left.mpr
    rintro _ hi ⟨x,hx,rfl⟩
    exact hx.2 (mem_iUnion₂.mpr ⟨i,lt,image_mono (sub i) hi,mem_image_of_mem p (sub j hx)⟩)
  refine ⟨B,fun _ => sdiff_subset,?_,?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact apart lt
    exact (apart gt).symm
  intro i
  have bad : (⋃ x ∈ p ⁻¹' shared i, {n | x ∈ C n}).Finite :=
    (hp _ (fin i)).biUnion fun x _ => hl x
  apply ((grow i 0).union bad).subset
  intro n hn
  apply or_iff_not_imp_right.mpr
  intro clean
  have empty : Y ∩ A i ∩ C n = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨m,row⟩
    exact hn.2 ⟨x,⟨m,fun lost => clean (mem_iUnion₂.mpr ⟨x,lost,row⟩)⟩,row⟩
  exact ⟨hn.1,by simp [empty]⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
