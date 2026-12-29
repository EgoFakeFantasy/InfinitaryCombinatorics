import InfinitaryCombinatorics.MAD.ModuloSmallPseudo

/-!
# One pseudointersection carrying many packet systems

We do not need a common almost upper bound of the individual answers
below the constraints. Work instead on finite sets. For every system
and every cutoff ask for a whole later packet. A pseudointersection
on this countable space keeps infinitely many packets of each system
and still satisfies all the constraints.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal Invariants MADTheory

variable {I R : Type} {X : Set ℕ} {K : I → SetIdeal ℕ} {T : R → Set ℕ}

theorem joint_packet_choice (si : #I < pseudoIntersectionNumber)
    (sr : #R < pseudoIntersectionNumber)
    (localData : ∀ i, ∃ P : ℕ → Set ℕ, (∀ n, (P n).Finite ∧ P n ⊆ X) ∧
      (∀ r, ∃ m : ℕ, ∀ n ≥ m, P n ⊆ T r) ∧
      ∀ S : Set ℕ, S.Infinite → Positive (K i) (⋃ n ∈ S, P n)) :
    ∃ Z ⊆ X, (∀ r, AlmostSubset Z (T r)) ∧ ∀ i, Positive (K i) Z := by
  classical
  cases isEmpty_or_nonempty I with
  | inl e =>
    exact ⟨∅,empty_subset _,fun _ => (finite_empty.subset sdiff_subset),fun i => isEmptyElim i⟩
  | inr e =>
    choose P spec thin large using localData
    choose N pastN using thin
    let test : R ⊕ (I × ℕ) → Set (ℕ × Finset ℕ) := Sum.elim
      (fun r => {z | (z.2 : Set ℕ) ⊆ T r})
      (fun b => {z | ∃ n ≥ b.2, P b.1 n ⊆ (z.2 : Set ℕ)})
    have small : #(R ⊕ (I × ℕ)) < pseudoIntersectionNumber := by
      have high := aleph0_lt_aleph_one.trans_le pseudo_bounds.1
      simp only [mk_sum,mk_prod,lift_id,mk_nat]
      exact add_lt_of_lt high.le sr (mul_lt_of_lt high.le si high)
    have many (u : Finset (R ⊕ (I × ℕ))) : {z | ∀ t ∈ u, z ∈ test t}.Infinite := by
      let s := Sum.inl ⁻¹' (u : Set (R ⊕ (I × ℕ)))
      let v := Sum.inr ⁻¹' (u : Set (R ⊕ (I × ℕ)))
      have hs : s.Finite := u.finite_toSet.preimage Sum.inl_injective.injOn
      have hv : v.Finite := u.finite_toSet.preimage Sum.inr_injective.injOn
      have pick (b : I × ℕ) : ∃ n ≥ b.2, ∀ r ∈ s, P b.1 n ⊆ T r := by
        obtain ⟨m,bd⟩ := (hs.image (N b.1)).bddAbove
        refine ⟨max b.2 m,le_max_left _ _,fun r hr => pastN b.1 r _ ?_⟩
        exact (bd (mem_image_of_mem _ hr)).trans (le_max_right _ _)
      choose n past good using pick
      let W := ⋃ b ∈ v, P b.1 (n b)
      have fin : W.Finite := hv.biUnion fun b _ => (spec b.1 (n b)).1
      let g (k : ℕ) := (k,fin.toFinset)
      have inj : Function.Injective g := fun _ _ eq => congrArg Prod.fst eq
      apply (infinite_range_of_injective inj).mono
      rintro _ ⟨m,rfl⟩ (r | b) ht
      · intro k hk
        obtain ⟨b,_,mem⟩ := mem_iUnion₂.mp (show k ∈ W from fin.mem_toFinset.mp hk)
        exact good b r ht mem
      · exact ⟨n b,past b,fun k hk => fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨b,ht,hk⟩)⟩
    obtain ⟨B,inf,below⟩ := FiniteSelection.countable_centered small test many
    let Z := ⋃ z ∈ B, (z.2 : Set ℕ) ∩ X
    refine ⟨Z,iUnion₂_subset fun _ _ => inter_subset_right,?_,?_⟩
    · intro r
      apply ((below (Sum.inl r)).biUnion (t := fun z => (z.2 : Set ℕ))
        (fun z _ => z.2.finite_toSet)).subset
      rintro k ⟨hk,out⟩
      obtain ⟨z,hz,mem,_⟩ := mem_iUnion₂.mp hk
      exact mem_iUnion₂.mpr ⟨z,⟨hz,fun h => out (h mem)⟩,mem⟩
    · intro i
      have manyP : {n | P i n ⊆ Z}.Infinite := by
        apply infinite_of_forall_exists_gt
        intro k
        obtain ⟨z,hz,h⟩ := (((AlmostSubset.refl B).inter
          (below (Sum.inr (i,k+1)))).infinite inf).nonempty
        obtain ⟨n,ge,mem⟩ := h
        refine ⟨n,fun x hx => mem_iUnion₂.mpr
          ⟨z,hz,mem hx,(spec i n).2 hx⟩,ge⟩
      intro sm
      apply large i _ manyP
      apply (K i).subset_small sm
      intro k hk
      obtain ⟨n,sub',mem⟩ := mem_iUnion₂.mp hk
      exact sub' mem

end InfinitaryCombinatorics.SetIdeal
