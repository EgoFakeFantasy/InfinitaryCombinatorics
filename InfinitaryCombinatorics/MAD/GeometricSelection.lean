import InfinitaryCombinatorics.MAD.ClosedGDeltaSelection
import InfinitaryCombinatorics.MAD.ConvergenceLocus
import InfinitaryCombinatorics.MAD.TriangleDual
import InfinitaryCombinatorics.MAD.TriangleTest

/-!
# Geometric criteria for universal positive selection

The image of the compact set of dual points gives a sufficient test
below the two cardinal bounds. For a dense countably compact union of
loci, direct positive selection removes both bounds and orthogonality.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal FreeUltra Cardinal TopologicalSpace

variable {ι : Type} {D : ι → ℕ → Set ℕ}

theorem universal_of_dual_images (dec : ∀ i, Antitone (D i))
    (dis : Pairwise (fun i j => Disjoint (chainLocus (D i)) (chainLocus (D j))))
    {θ : Cardinal.{0}} (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (hits : ∀ g : ℕ → ℕ, ∀ inj : Triangular.support.InjOn g,
      (range (Triangular.imagePoint inj) ∩ ⋃ i, chainLocus (D i)).Nonempty) :
    UniversalSelection (fun i => chainPIdeal (D i)) θ := by
  have orth := (orthogonalIdeals_chainPIdeal_iff D).mpr dis
  refine NoWidthObstruction.universal ?_ orth (fun i => chainPIdeal_pIdeal (D i)) size split
  apply noWidthObstruction_of_triangle dec orth size split
  exact fun g inj => (Triangular.exists_positive_preimages_iff dec inj).mpr (hits g inj)

theorem universal_of_dense_countably_compact
    (hd : Dense (⋃ i, chainLocus (D i))) (hc : IsCountablyCompact (⋃ i, chainLocus (D i)))
    (θ : Cardinal.{0}) :
    UniversalSelection (fun i => chainPIdeal (D i)) θ := by
  intro p hp T
  have cl := fun i => isClosed_chainLocus (D i)
  have gd := fun i => isGδ_chainLocus (D i)
  have select (C : ℕ → Set ℕ) :
      PositiveSelection (fun i => (chainPIdeal (D i)).restrictAlong p) (blockWidth C) T θ := by
    intro A ha _ _ _ pos
    obtain ⟨i,Z,sub,good,inside⟩ := select_width_closed_gdelta ha hd hc cl gd hp pos
    exact ⟨Z,sub,good,i,(small_restrictAlong_iff _ _ _).mpr
      (shadow_subset_chainLocus.mp inside)⟩
  exact ⟨by rw [← blockWidth_univ]; exact select _,fun C _ _ => select C⟩

/-- The evaluation map can be composed with any finite-to-one sampling.
The limit is obtained inside a single geometric fiber. -/
theorem select_limit_fiber {X : Type*} [TopologicalSpace X] [CountablyCompactSpace X]
    [FirstCountableTopology X] {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y : Set ℕ} {p : ℕ → ℕ}
    (ha : ADFamily A) (hp : FiniteToOne p) (pos : Positive (generatedMod (blockWidth C) A) Y)
    (u : ℕ → X) :
    ∃ x, ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧
      shadow (p '' Z) ⊆ limitLocus u x :=
  select_width_closed_gdelta (D := limitLocus u) ha (dense_convergentLocus u)
    (isCountablyCompact_convergentLocus u) (isClosed_limitLocus u) (isGδ_limitLocus u) hp pos

end InfinitaryCombinatorics.MADTheory
