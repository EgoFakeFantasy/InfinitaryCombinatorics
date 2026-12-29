import InfinitaryCombinatorics.Invariants.TowerSelection
import InfinitaryCombinatorics.MAD.FSigmaDiagonal

/-!
# Positive pseudointersections below 𝔭 for Fσ ideals

Take an ordinary pseudointersection on a countable space of finite
subsets. Each positivity test asks that the finite subset include
a witness for that test. An extra natural coordinate makes every
consistent finite collection of requirements hold at infinitely many
points, even when all its witnesses can be chosen inside a finite set.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants

/-- A fixed restriction X is preserved literally. The other constraints
are met modulo finite sets. Admissibility is unnecessary. -/
theorem FSigma.positive_pseudo_of_lt_p {J : SetIdeal ℕ} (hf : FSigma J)
    {I : Type} (size : #I < pseudoIntersectionNumber) (T : I → Set ℕ) {X : Set ℕ}
    (center : ∀ s : Set I, s.Finite → Positive J {k ∈ X | ∀ i ∈ s, k ∈ T i}) :
    ∃ Y ⊆ X, Positive J Y ∧ ∀ i, AlmostSubset Y (T i) := by
  classical
  obtain ⟨F,tests⟩ := hf.blockers
  let test : I ⊕ ℕ → Set (ℕ × Finset ℕ) := Sum.elim
    (fun i => {z | (z.2 : Set ℕ) ⊆ T i})
    (fun n => {z | ∃ t ∈ F n, (t : Set ℕ) ⊆ (z.2 : Set ℕ) ∩ X})
  have small : #(I ⊕ ℕ) < pseudoIntersectionNumber := by
    have high := aleph0_lt_aleph_one.trans_le pseudo_bounds.1
    simp only [mk_sum,lift_id,mk_nat]
    exact add_lt_of_lt high.le size high
  have many (u : Finset (I ⊕ ℕ)) : {z | ∀ i ∈ u, z ∈ test i}.Infinite := by
    let s := Sum.inl ⁻¹' (u : Set (I ⊕ ℕ))
    let v := Sum.inr ⁻¹' (u : Set (I ⊕ ℕ))
    have hs : s.Finite := u.finite_toSet.preimage Sum.inl_injective.injOn
    have hv : v.Finite := u.finite_toSet.preimage Sum.inr_injective.injOn
    choose t mem sub using (tests _).mp (center s hs)
    let P := ⋃ n ∈ v, (t n : Set ℕ)
    have fin : P.Finite := hv.biUnion (fun n _ => (t n).finite_toSet)
    let g (n : ℕ) := (n,fin.toFinset)
    have inj : Function.Injective g := fun _ _ e => congrArg Prod.fst e
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨m,rfl⟩ (i | n) hi
    · intro k hk
      obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp (show k ∈ P from fin.mem_toFinset.mp hk)
      exact (sub j hj).2 i hi
    · exact ⟨t n,mem n,fun k hk =>
        ⟨fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨n,hi,hk⟩),(sub n hk).1⟩⟩
  let : Nonempty (I ⊕ ℕ) := ⟨Sum.inr 0⟩
  obtain ⟨B,inf,below⟩ := FiniteSelection.countable_centered small test many
  let Y := ⋃ z ∈ B, (z.2 : Set ℕ) ∩ X
  refine ⟨Y,?_,(tests _).mpr ?_,?_⟩
  · intro k hk
    obtain ⟨_,_,h⟩ := mem_iUnion₂.mp hk
    exact h.2
  · intro n
    obtain ⟨z,hz,hit⟩ := (((AlmostSubset.refl B).inter
      (below (Sum.inr n))).infinite inf).nonempty
    obtain ⟨t,ht,sub⟩ := hit
    exact ⟨t,ht,fun k hk => mem_iUnion₂.mpr ⟨z,hz,sub hk⟩⟩
  intro i
  apply ((below (Sum.inl i)).biUnion (t := fun z => (z.2 : Set ℕ))
    (fun z _ => z.2.finite_toSet)).subset
  rintro k ⟨hk,out⟩
  obtain ⟨z,hz,mem,_⟩ := mem_iUnion₂.mp hk
  exact mem_iUnion₂.mpr ⟨z,⟨hz,fun h => out (h mem)⟩,mem⟩

end InfinitaryCombinatorics.SetIdeal
