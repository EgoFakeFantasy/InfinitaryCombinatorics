import InfinitaryCombinatorics.MAD.SupportComponents
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Disjointed
import Mathlib.Topology.Separation.Regular

/-!
# Disjoint compact decompositions of Fσ sets

The part of a closed set not covered by earlier closed sets is relatively
open. Decomposing the ambient open set into disjoint clopens makes each
piece of that layer compact.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [ZeroDimensionalSpace X]

/-- A countable clopen cover of an open set can be made disjoint by
subtracting the finitely many earlier members at each step. -/
theorem disjoint_clopens_of_isOpen {V : Set X} (h : IsOpen V) :
    ∃ B : ℕ → Set X, (∀ n, IsClopen (B n)) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧ V = ⋃ n, B n := by
  obtain ⟨s,hs,hc,hV⟩ := isTopologicalBasis_isClopen.exists_countable_biUnion_of_isOpen h
  obtain ⟨B,hB⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hb (n : ℕ) : IsClopen (B n) := by
    have hn : B n ∈ insert ∅ s := by rw [hB]; exact mem_range_self n
    rcases mem_insert_iff.mp hn with he | he
    · rw [he]
      exact isClopen_empty
    · exact hs he
  refine ⟨disjointed B,?_,disjoint_disjointed B,?_⟩
  · exact fun n => disjointedRec (p := IsClopen) (fun _ j ht => ht.diff (hb j)) (hb n)
  · rw [iUnion_disjointed, ← sUnion_range B, ← hB, sUnion_insert, empty_union, sUnion_eq_biUnion]
    exact hV

/-- In a compact second countable zero-dimensional space, every Fσ set
is a countable disjoint union of compact sets. Empty pieces are allowed. -/
theorem IsFσSet.disjoint_compacts_of_zeroDimensional [CompactSpace X]
    {U : Set X} (h : IsFσSet U) :
    ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧ U = ⋃ n, K n := by
  obtain ⟨C,hC,rfl⟩ := h
  have layer (n : ℕ) : ∃ K : ℕ → Set X, (∀ m, IsCompact (K m)) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧ disjointed C n = ⋃ m, K m := by
    have ho : IsOpen (⋂ m < n, (C m)ᶜ) :=
      (finite_Iio_nat n).isOpen_biInter (f := fun m => (C m)ᶜ) fun m _ => (hC m).isOpen_compl
    obtain ⟨B,hB,hd,he⟩ := disjoint_clopens_of_isOpen ho
    refine ⟨fun m => C n ∩ B m,fun m => ((hC n).inter (hB m).isClosed).isCompact,?_,?_⟩
    · exact fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right
    · rw [disjointed_eq_inter_compl, he, inter_iUnion]
  choose K hk hd he using layer
  have sub (n m : ℕ) : K n m ⊆ disjointed C n := by
    rw [he n]
    exact subset_iUnion (K n) m
  let L (ij : ℕ × ℕ) := K ij.1 ij.2
  have disj : Pairwise (fun i j => Disjoint (L i) (L j)) := by
    rintro ⟨i,m⟩ ⟨j,n⟩ hne
    by_cases hij : i = j
    · subst j
      exact hd i (fun hmn => hne (congrArg (Prod.mk i) hmn))
    · exact (disjoint_disjointed C hij).mono (sub i m) (sub j n)
  refine ⟨fun n => L (Nat.pairEquiv.symm n),fun n => hk _ _,?_,?_⟩
  · exact fun _ _ hij => disj (Nat.pairEquiv.symm.injective.ne hij)
  · rw [Nat.pairEquiv.symm.surjective.iUnion_comp L, iUnion_prod' L]
    change (⋃ n, C n) = ⋃ n, ⋃ m, K n m
    simp_rw [← he]
    exact (iUnion_disjointed (f := C)).symm

/-- The compact decomposition on Cantor space. -/
theorem IsFσSet.disjoint_compacts {U : Set (ℕ → Bool)} (h : IsFσSet U) :
    ∃ K : ℕ → Set (ℕ → Bool), (∀ n, IsCompact (K n)) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧ U = ⋃ n, K n :=
  h.disjoint_compacts_of_zeroDimensional

end InfinitaryCombinatorics.MADTheory
