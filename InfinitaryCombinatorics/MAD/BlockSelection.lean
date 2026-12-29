import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.BlockAssembly
import Mathlib.Data.Nat.Pairing

/-!
# Separating positive sets for a locally finite family of blocks

At stage (i,k) choose a piece of T i failing test k on a block, avoiding
all blocks up to the previous cutoff. Local finiteness bounds the indices
of every block that meets these points. The resulting intervals of indices
are disjoint, even when the original blocks overlap.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

variable {J : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}

/-- Thin countably many positive sets simultaneously so that each block
meets at most one selected row. Pairwise disjointness of blocks is unnecessary. -/
theorem separate_block_traces (h : BlockPresentation J C B) (hj : Admissible J)
    (T : ℕ → Set ℕ) (hp : ∀ i, Positive J (T i)) :
    ∃ S : ℕ → Set ℕ, (∀ i, S i ⊆ T i) ∧ (∀ i, Positive J (S i)) ∧
      ∀ n, ∃ i, ((⋃ j, S j) ∩ C n) ⊆ S i := by
  let P (m : ℕ) (W : Set ℕ) := W ⊆ T (Nat.unpair m).1 ∧
    ∃ b, W ⊆ C b ∧ ¬ B (Nat.unpair m).2 b W
  have step (m : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ W : Set ℕ, W.Finite ∧ Disjoint W F ∧ P m W := by
    let i := (Nat.unpair m).1
    have ex : ∃ b, ¬ B (Nat.unpair m).2 b ((T i \ F) ∩ C b) := by
      by_contra! pass
      have rest := (h.small (T i \ F)).mpr ⟨_,pass⟩
      apply hp i
      apply J.subset_small (J.union_small (hj.finite_small fin) rest)
      exact fun _ hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
    obtain ⟨b,hb⟩ := ex
    exact ⟨_,(h.finite b).subset inter_subset_right,
      Disjoint.mono_left inter_subset_left disjoint_sdiff_left,
      fun _ m => m.1.1,b,inter_subset_right,hb⟩
  obtain ⟨V,v,sep⟩ := assemble_blocks h.finite h.locallyFinite P step
  have row (i k : ℕ) : V (Nat.pair i k) ⊆ T i ∧
      ∃ b, V (Nat.pair i k) ⊆ C b ∧ ¬ B k b (V (Nat.pair i k)) := by
    simpa only [P,Nat.unpair_pair] using v (Nat.pair i k)
  let S (i : ℕ) := ⋃ k, V (Nat.pair i k)
  refine ⟨S,fun i => iUnion_subset fun k => (row i k).1,?_,?_⟩
  · intro i hs
    obtain ⟨k,hk⟩ := (h.small (S i)).mp hs
    obtain ⟨b,t,large⟩ := (row i k).2
    have inside : V (Nat.pair i k) ⊆ S i ∩ C b :=
      fun _ hx => ⟨mem_iUnion.mpr ⟨k,hx⟩,t hx⟩
    exact large (h.down inside (hk _))
  · intro n
    obtain ⟨j,sub⟩ := sep n
    refine ⟨(Nat.unpair j).1,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.1
    obtain ⟨k,hxk⟩ := mem_iUnion.mp hi
    have mem := sub (show x ∈ (⋃ m, V m) ∩ C n from
      ⟨mem_iUnion.mpr ⟨Nat.pair i k,hxk⟩,hx.2⟩)
    exact mem_iUnion.mpr ⟨(Nat.unpair j).2,by rw [Nat.pair_unpair]; exact mem⟩

end InfinitaryCombinatorics.MADTheory
