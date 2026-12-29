import InfinitaryCombinatorics.Invariants.CompactPartition
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Separation.Hausdorff

/-!
# Large pieces of a compact partition of Baire space

A set of size below the continuum misses a closed copy of Baire space.
Pulling the partition back along that copy discards all pieces contained
in the exceptional set, without changing compactness or disjointness.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Topology

/-- Fix the first coordinate in each pair outside the projection of B.
The second coordinates then parametrize a closed copy of Baire space. -/
theorem exists_baire_closedEmbedding_avoiding {B : Set (ℕ → ℕ)} (hB : #B < 𝔠) :
    ∃ e : (ℕ → ℕ) → (ℕ → ℕ), IsClosedEmbedding e ∧ ∀ x, e x ∉ B := by
  let p (x : ℕ → ℕ) (n : ℕ) := (Nat.unpair (x n)).1
  have card : #(ℕ → ℕ) = 𝔠 := by
    simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
  have small : #(p '' B) < #(ℕ → ℕ) := mk_image_le.trans_lt (hB.trans_eq card.symm)
  obtain ⟨r,hr⟩ := compl_nonempty_of_mk_lt_mk small
  let e (x : ℕ → ℕ) (n : ℕ) := Nat.pair (r n) (x n)
  refine ⟨e,?_,fun x hx => hr ⟨e x,hx,?_⟩⟩
  · refine IsClosedEmbedding.piMap (A := fun _ : ℕ => ℕ) (B := fun _ : ℕ => ℕ)
      (f := fun n => Nat.pair (r n)) fun n => ?_
    have inv : Function.LeftInverse (fun k => (Nat.unpair k).2) (Nat.pair (r n)) := by
      intro k
      simp
    exact inv.isClosedEmbedding continuous_of_discreteTopology continuous_of_discreteTopology
  · funext n
    simp [p,e]

variable {I : Type} (K : I → Set (ℕ → ℕ))
    (hc : ∀ i, IsCompact (K i)) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (cov : ⋃ i, K i = Set.univ)

include hc hd cov

/-- Discard every piece indexed by T when their union has size below
the continuum. Both the original and the remaining families may have empty pieces. -/
theorem compactPartitionNumber_le_compl (T : Set I) (small : #(⋃ i ∈ T, K i) < 𝔠) :
    compactPartitionNumber ≤ #(Tᶜ : Set I) := by
  obtain ⟨e,he,avoid⟩ := exists_baire_closedEmbedding_avoiding small
  apply compactPartitionNumber_le (fun i : (Tᶜ : Set I) => e ⁻¹' K i.val)
  · exact fun i => he.isCompact_preimage (hc i.val)
  · intro i j ne
    have hne : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
    exact (hd hne).preimage e
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show e x ∈ ⋃ i, K i by rw [cov]; exact mem_univ _)
    have hn : i ∉ T := fun ht => avoid x (mem_iUnion₂.mpr ⟨i,ht,hi⟩)
    exact mem_iUnion.mpr ⟨⟨i,hn⟩,hi⟩

/-- For a partition with fewer than continuum many pieces, any fixed
cardinal cutoff below the continuum still leaves at least 𝔞_T larger pieces. -/
theorem compactPartitionNumber_le_large (hi : #I < 𝔠) {μ : Cardinal} (hμ : μ < 𝔠) :
    compactPartitionNumber ≤ #{i | μ < #(K i)} := by
  let T := {i | #(K i) ≤ μ}
  have bound : (⨆ i : T, #(K i.val)) ≤ μ := ciSup_le' fun i : T => i.property
  have small : #(⋃ i ∈ T, K i) < 𝔠 :=
    (mk_biUnion_le K T).trans_lt (Cardinal.mul_lt_of_lt aleph0_le_continuum
      ((mk_set_le T).trans_lt hi) (bound.trans_lt hμ))
  have eq : {i | μ < #(K i)} = (Tᶜ : Set I) := by
    ext i
    exact (show μ < #(K i) ↔ ¬ #(K i) ≤ μ from not_le.symm)
  rw [eq]
  exact compactPartitionNumber_le_compl K hc hd cov T small

/-- In particular, the uncountable pieces alone give the lower bound. -/
theorem compactPartitionNumber_le_uncountable (hi : #I < 𝔠) :
    compactPartitionNumber ≤ #{i | ¬ (K i).Countable} := by
  have eq : {i | ¬ (K i).Countable} = {i | ℵ₀ < #(K i)} := by
    ext i
    exact (not_congr le_aleph0_iff_set_countable.symm).trans not_le
  rw [eq]
  exact compactPartitionNumber_le_large K hc hd cov hi aleph0_lt_continuum

end InfinitaryCombinatorics.MADTheory
