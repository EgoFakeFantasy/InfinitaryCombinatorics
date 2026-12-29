import InfinitaryCombinatorics.MAD.InjectiveRefinement
import InfinitaryCombinatorics.MAD.InjectiveWidth
import InfinitaryCombinatorics.MAD.SelectionMaps

/-!
# Transporting a width obstruction to an injective image

Replace the old family by one maximal representative for each active
component. Their images are almost disjoint. On the chosen domain
they generate exactly the same ideal as all the component sets.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type} {K : ι → SetIdeal ℕ} {p : ℕ → ℕ} {C : ℕ → Set ℕ}
  {θ : Cardinal.{0}} {Y : Set ℕ}

theorem TraceObstruction.injective_refinement
    (obs : TraceObstruction (fun i => (K i).restrictAlong p) (blockWidth C) Y θ)
    (orth : OrthogonalIdeals K) (hp : FiniteToOne p)
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ t ∈ componentSets K) :
    ∃ W ⊆ Y, W.InjOn p ∧ TraceObstruction K (blockWidth (imageBlocks p W C)) (p '' W) θ := by
  let L := fun i => (K i).restrictAlong p
  let J := blockWidth C
  have proper : J.IsProper := fun all =>
    obs.1 (le_generatedMod J _ _ (J.subset_small all fun _ _ => trivial))
  obtain ⟨D,ha,spec,eq⟩ := obs.representatives (blockWidth_admissible proper)
    (orth.restrictAlong hp)
  have bound : #(range D) ≤ θ := mk_range_le.trans obs.2.1
  have pos : Positive (generatedMod J (range D)) Y := by
    have le : PcfProject.Ideal.Le (generatedMod J (range D)) (generatedMod J (componentSets L)) := by
      refine generatedMod_le_iff.mpr ⟨le_generatedMod _ _,?_⟩
      rintro _ ⟨i,rfl⟩
      exact generatedMod_mem J ⟨i.val,(spec i).2.1⟩
    exact fun h => obs.1 (le _ h)
  have apart : ∀ a ∈ range D, ∀ b ∈ range D, a ≠ b → (p '' a ∩ p '' b).Finite := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
    exact orth _ _ (fun he => ne (congrArg D (Subtype.ext he))) _
      ((small_restrictAlong_iff _ _ _).mp (spec i).2.1) _
      ((small_restrictAlong_iff _ _ _).mp (spec j).2.1)
  have trace (s : Set ℕ) (hs : s ∈ componentSets L) :
      (generatedMod J (range D)).Small (· ∈ (s ∩ Y : Set ℕ)) := by
    obtain ⟨i,hi⟩ := hs
    unfold J
    rw [eq]
    exact generatedMod_mem _ ⟨⟨i,(L i).subset_small hi fun _ m => m.1⟩,inter_subset_right⟩
  have small (s : Set ℕ) (hs : s ∈ componentSets K) :
      (generatedMod J (range D)).Small (· ∈ (p ⁻¹' s ∩ Y : Set ℕ)) := by
    obtain ⟨i,hi⟩ := hs
    exact trace _ ⟨i,(small_restrictAlong_iff _ _ _).mpr
      ((K i).subset_small hi fun _ m => image_preimage_subset p s m)⟩
  obtain ⟨W,inc,large,inj⟩ := BlockRows.injective_refinement ha (bound.trans_lt size)
    (bound.trans_lt split) hp hc dis pos apart dense small
  have le : PcfProject.Ideal.Le (generatedMod J (componentSets L))
      ((generatedMod J (range D)).localize (· ∈ Y)) :=
    generatedMod_le_iff.mpr
      ⟨fun _ h => le_generatedMod J _ _ (J.subset_small h fun _ m => m.1),trace⟩
  refine ⟨W,inc,inj,(obs.mono inc ?_).injOn inj⟩
  exact fun h => large ((generatedMod J (range D)).subset_small (le _ h) fun _ m => ⟨m,inc m⟩)

end InfinitaryCombinatorics.MADTheory
