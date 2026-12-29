import InfinitaryCombinatorics.MAD.TracePullback

/-!
# Injective images of block-width tests

On a domain where the map is injective, the pushforward of the localized
ideal measures width on the images of the restricted blocks. The equality
of widths holds even for infinite blocks.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal

def imageBlocks (p : ℕ → ℕ) (W : Set ℕ) (C : ℕ → Set ℕ) (n : ℕ) :=
  p '' (W ∩ C n)

theorem pushforward_blockWidth {p : ℕ → ℕ} {W : Set ℕ} (inj : W.InjOn p)
    (C : ℕ → Set ℕ) :
    ((blockWidth C).localize (· ∈ W)).pushforward p = blockWidth (imageBlocks p W C) := by
  apply PcfProject.Ideal.ext
  intro q
  let s := {i | q i}
  change (∃ k : ℕ, ∀ n, (((p ⁻¹' s) ∩ W) ∩ C n).encard ≤ (k : ENat)) ↔
    ∃ k : ℕ, ∀ n, (s ∩ imageBlocks p W C n).encard ≤ (k : ENat)
  refine exists_congr fun k => forall_congr' fun n => ?_
  have sub : (p ⁻¹' s) ∩ (W ∩ C n) ⊆ W := fun _ m => m.2.1
  rw [inter_assoc,imageBlocks,← image_preimage_inter,(inj.mono sub).encard_image]

theorem imageBlocks_finite (p : ℕ → ℕ) (W : Set ℕ) {C : ℕ → Set ℕ}
    (hc : ∀ n, (C n).Finite) : ∀ n, (imageBlocks p W C n).Finite :=
  fun n => ((hc n).subset (show W ∩ C n ⊆ C n from inter_subset_right)).image p

theorem imageBlocks_disjoint {p : ℕ → ℕ} {W : Set ℕ} {C : ℕ → Set ℕ}
    (inj : W.InjOn p) (dis : Pairwise (fun i j => Disjoint (C i) (C j))) :
    Pairwise (fun i j => Disjoint (imageBlocks p W C i) (imageBlocks p W C j)) := by
  intro i j ne
  unfold imageBlocks
  apply disjoint_image_image
  intro a ha b hb eq
  have same := inj ha.1 hb.1 eq
  exact disjoint_left.mp (dis ne) ha.2 (same.symm ▸ hb.2)

theorem TraceObstruction.injOn {ι : Type} {K : ι → SetIdeal ℕ} {C : ℕ → Set ℕ}
    {p : ℕ → ℕ} {W : Set ℕ} {θ : Cardinal.{0}}
    (obs : TraceObstruction (fun i => (K i).restrictAlong p) (blockWidth C) W θ)
    (inj : W.InjOn p) : TraceObstruction K (blockWidth (imageBlocks p W C)) (p '' W) θ := by
  rw [← pushforward_blockWidth inj C]
  exact (traceObstruction_restrictAlong_iff K (blockWidth C) p W θ).mp obs

end InfinitaryCombinatorics.MADTheory
