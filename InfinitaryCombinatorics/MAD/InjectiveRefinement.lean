import InfinitaryCombinatorics.MAD.StableWidths
import InfinitaryCombinatorics.MAD.FiniteGrowth
import InfinitaryCombinatorics.MAD.FiberWidth
import InfinitaryCombinatorics.MAD.TransversalWidth
import InfinitaryCombinatorics.MAD.DistinctImages
import InfinitaryCombinatorics.MAD.RowSelectors
import InfinitaryCombinatorics.MAD.ManyHits

/-!
# An injective positive refinement

When infinitely many traces grow, make their images disjoint modulo
finite removals and select one hit per trace per retained row.
When only finitely many grow, remove them. Density bounds the widths
of individual fibers and gives a positive transversal.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal Cardinal

variable {C : ℕ → Set ℕ} {p : ℕ → ℕ} {A : Set (Set ℕ)} {Y D : Set ℕ}

theorem injective_of_many_growing (ha : ADFamily A) (hp : FiniteToOne p)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite) (inf : D.Infinite)
    (apart : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (p '' a ∩ p '' b).Finite)
    (many : {a ∈ A | grows C (Y ∩ a) D}.Infinite) :
    ∃ W ⊆ Y, Positive (generatedMod (blockWidth C) A) W ∧ W.InjOn p := by
  let F := {a ∈ A | grows C (Y ∩ a) D}
  let e := many.natEmbedding F
  let L (i : ℕ) := (e i).val
  have inj : Function.Injective L := Subtype.val_injective.comp e.injective
  have mem (i) : L i ∈ A := (e i).property.1
  have grow (i) : grows C (Y ∩ L i) D := (e i).property.2
  have orth (i j) (ne : i ≠ j) : (p '' L i ∩ p '' L j).Finite :=
    apart _ (mem i) _ (mem j) (fun eq => ne (inj eq))
  obtain ⟨B,sub,sep,hit⟩ := disjoint_image_thinning hp hl orth grow
  obtain ⟨W,inc,mono,E,_,hi,hits⟩ := select_distinct_rows (Y := Y) hp hc hl inf
    (fun i => (sub i).trans inter_subset_left) sep hit
  refine ⟨W,inc,positive_of_many_hits ha hl hi inj mem ?_,mono⟩
  exact fun i => (hits i).subset fun _ m => ⟨m.1,
    fun h => m.2 (h.mono (inter_subset_inter ((sub i).trans inter_subset_right) Subset.rfl))⟩

/-- The identical map must pull every component set back into the
localized generated ideal. The old family need not be a maximal family. -/
theorem injective_refinement {ι : Type} {K : ι → SetIdeal ℕ}
    (ha : ADFamily A) (size : #A < almostDisjointnessNumber)
    (split : #A < R0.splittingNumber) (hp : FiniteToOne p)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) Y)
    (apart : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (p '' a ∩ p '' b).Finite)
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ t ∈ componentSets K)
    (small : ∀ s ∈ componentSets K,
      (generatedMod (blockWidth C) A).Small (· ∈ (p ⁻¹' s ∩ Y : Set ℕ))) :
    ∃ W ⊆ Y, Positive (generatedMod (blockWidth C) A) W ∧ W.InjOn p := by
  obtain ⟨E,inf,_,large,stable⟩ := stable_widths ha size split hc dis pos
  have hl := locallyFinite_of_disjoint dis
  rcases {a ∈ A | grows C (Y ∩ a) E}.finite_or_infinite with fin|many
  · obtain ⟨W,inc,wide,reduce⟩ := finite_growth_remainder hc dis
      (large E Subset.rfl inf) stable fin
    have bounds := bounded_fibers hp dense (C := C) (W := W) (fun s hs =>
      (blockWidth C).subset_small (reduce _ (small s hs))
        fun _ m => ⟨⟨m.1,inc m.2⟩,m.2⟩)
    obtain ⟨Z,sub,hz,inj⟩ := positive_injective_width hp hc hl wide bounds
    exact ⟨Z,sub.trans inc,fun h => hz ((blockWidth C).subset_small (reduce Z h)
      fun _ m => ⟨m,sub m⟩),inj⟩
  exact injective_of_many_growing ha hp hc hl inf apart many

end InfinitaryCombinatorics.MADTheory.BlockRows
