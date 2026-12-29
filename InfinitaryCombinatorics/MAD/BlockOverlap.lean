import InfinitaryCombinatorics.MAD.BlockAssembly

/-!
# A common trace for two bounded-width ideals

Choose successively larger pieces of the D-blocks so that each C-block
meets at most one piece. Their union is already positive for D, so ideal
inclusion gives positivity for C on the very same set.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

theorem blockWidth_common_trace {C D : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hd : ∀ n, (D n).Finite) (hp : (blockWidth D).IsProper)
    (le : PcfProject.Ideal.Le (blockWidth C) (blockWidth D)) :
    ∃ Y : Set ℕ, Positive (blockWidth C) Y ∧ ∀ n, ∃ i, Y ∩ C n ⊆ D i := by
  let P (k : ℕ) (W : Set ℕ) := ∃ i, W ⊆ D i ∧ (k : ENat) < W.encard
  have step (k : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ W : Set ℕ, W.Finite ∧ Disjoint W F ∧ P k W := by
    obtain ⟨i,wide⟩ := exists_large_sdiff hp k fin
    exact ⟨D i \ F,(hd i).subset sdiff_subset,disjoint_sdiff_left,i,sdiff_subset,wide⟩
  obtain ⟨S,large,trace⟩ := assemble_blocks hc hl P step
  let Y := ⋃ j, S j
  have pos : Positive (blockWidth D) Y := by
    rintro ⟨k,hk⟩
    obtain ⟨i,sub,wide⟩ := large k
    have inside : S k ⊆ Y ∩ D i := fun _ hx => ⟨mem_iUnion.mpr ⟨k,hx⟩,sub hx⟩
    exact wide.not_ge ((encard_le_encard inside).trans (hk i))
  refine ⟨Y,fun small => pos (le _ small),fun n => ?_⟩
  obtain ⟨j,hj⟩ := trace n
  obtain ⟨i,sub,_⟩ := large j
  exact ⟨i,hj.trans sub⟩

end InfinitaryCombinatorics.MADTheory
