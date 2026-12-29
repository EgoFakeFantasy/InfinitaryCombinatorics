import InfinitaryCombinatorics.Invariants.Classical
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Nat
import Mathlib.Order.Bounds.Image

/-!
# The compact partition number of Baire space

The invariant 𝔞_T is the least size of a partition of Baire space into
nonempty compact sets. Its lower bound by 𝔡 holds even for compact covers.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Cardinal

def BaireCompactPartition (A : Set (Set (ℕ → ℕ))) : Prop :=
  (∀ a ∈ A, a.Nonempty ∧ IsCompact a) ∧ A.Pairwise Disjoint ∧ ⋃₀ A = Set.univ

noncomputable def compactPartitionNumber : Cardinal := minimumSize BaireCompactPartition

/-- Discard empty pieces before taking the cardinality of the partition. -/
private theorem partition_of_indexed {I : Type} (K : I → Set (ℕ → ℕ))
    (hc : ∀ i, IsCompact (K i)) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (cov : ⋃ i, K i = Set.univ) :
    ∃ A, BaireCompactPartition A ∧ #A ≤ #I := by
  let A := {a ∈ range K | a.Nonempty}
  have sub : A ⊆ range K := fun _ h => h.1
  refine ⟨A,⟨?_,?_,?_⟩,(mk_le_mk_of_subset sub).trans mk_range_le⟩
  · rintro _ ⟨⟨i,rfl⟩,ne⟩
    exact ⟨ne,hc i⟩
  · rintro _ ⟨⟨i,rfl⟩,_⟩ _ ⟨⟨j,rfl⟩,_⟩ ne
    exact hd (fun e => ne (congrArg K e))
  · apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, K i by rw [cov]; exact mem_univ _)
    exact mem_sUnion.mpr ⟨K i,⟨mem_range_self i,x,hi⟩,hi⟩

/-- A pairwise disjoint indexed compact cover may include empty pieces. -/
theorem compactPartitionNumber_le {I : Type} (K : I → Set (ℕ → ℕ))
    (hc : ∀ i, IsCompact (K i)) (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    (cov : ⋃ i, K i = Set.univ) : compactPartitionNumber ≤ #I := by
  obtain ⟨A,hA,le⟩ := partition_of_indexed K hc hd cov
  exact (minimumSize_le hA).trans le

private theorem singleton_partition :
    ∃ A, BaireCompactPartition A ∧ #A ≤ 𝔠 := by
  have h := partition_of_indexed (fun x : ℕ → ℕ => {x}) (fun _ => isCompact_singleton)
    (by
      intro x y ne
      exact disjoint_left.mpr fun z hx hy =>
        ne ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)))
    (eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr ⟨x,mem_singleton x⟩)
  simpa only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0] using h

theorem exists_minimum_compactPartition :
    ∃ A, BaireCompactPartition A ∧ #A = compactPartitionNumber := by
  obtain ⟨A,hA,_⟩ := singleton_partition
  exact minimumSize_attained ⟨A,hA⟩

theorem compactPartitionNumber_le_continuum : compactPartitionNumber ≤ 𝔠 := by
  obtain ⟨A,hA,le⟩ := singleton_partition
  exact (minimumSize_le hA).trans le

theorem bddAbove_baire_of_compact {K : Set (ℕ → ℕ)} (h : IsCompact K) : BddAbove K :=
  bddAbove_pi.mpr fun n =>
    (h.image (continuous_apply (A := fun _ : ℕ => ℕ) n)).finite_of_discrete.bddAbove

/-- Each coordinate projection of a compact set is finite. Choosing one
pointwise bound per piece therefore gives a dominating family. -/
theorem dominatingNumber_le_of_compact_cover {A : Set (Set (ℕ → ℕ))}
    (hc : ∀ a ∈ A, IsCompact a) (cov : ⋃₀ A = Set.univ) : dominatingNumber ≤ #A := by
  choose g hg using fun a : A => bddAbove_baire_of_compact (hc a.val a.property)
  have dom : Dominating (range g) := by
    intro x
    obtain ⟨a,ha,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ A by rw [cov]; exact mem_univ _)
    exact ⟨_,mem_range_self (⟨a,ha⟩ : A),0,fun n _ => hg ⟨a,ha⟩ hx n⟩
  exact (minimumSize_le dom).trans mk_range_le

theorem dominatingNumber_le_compactPartitionNumber :
    dominatingNumber ≤ compactPartitionNumber := by
  obtain ⟨A,hA,e⟩ := exists_minimum_compactPartition
  exact (dominatingNumber_le_of_compact_cover (fun a ha => (hA.1 a ha).2) hA.2.2).trans_eq e

end InfinitaryCombinatorics.Invariants
