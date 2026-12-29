import InfinitaryCombinatorics.MAD.WidthDensity
import InfinitaryCombinatorics.MAD.SelectionMaps
import InfinitaryCombinatorics.MAD.Escape
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Ordinary selection from dense component sets

An infinite orthogonal set has infinite image under every finite-to-one
map. Density provides a component set in that image. A choice of one
preimage per value gives an orthogonal selector on which the map is
injective.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type} {K : ι → SetIdeal ℕ} {p : ℕ → ℕ} {T : Set ℕ}

/-- Only old members with infinite trace on the domain count toward
the cardinal bound. The old family need not be assigned to components. -/
theorem orthogonal_selection_of_density {A : Set (Set ℕ)} (hp : FiniteToOne p)
    (dense : ∀ D : Set ℕ, D.Infinite → ∃ E ⊆ D, E.Infinite ∧ E ∈ componentSets K)
    (ha : ADFamily A) (pos : ¬ InIdeal A T) (few : #(traces A T) < almostDisjointnessNumber) :
    ∃ Z ⊆ T, Z.Infinite ∧ Z ∈ Orthogonal A ∧ Z.InjOn p ∧
      Z ∈ componentSets (fun i => (K i).restrictAlong p) := by
  obtain ⟨D,sub,inf,orth⟩ := escape_of_small_traces ha pos few
  have image : (p '' D).Infinite :=
    fun fin => inf ((hp _ fin).subset (subset_preimage_image p D))
  obtain ⟨E,inc,hi,he⟩ := dense _ image
  obtain ⟨Z,hz,inj,eq⟩ := (show SurjOn p D E from inc).exists_subset_injOn_image_eq
  refine ⟨Z,hz.trans sub,fun fin => hi (eq ▸ fin.image p),?_,inj,?_⟩
  · exact fun a m => (orth a m).subset (fun _ h => ⟨hz h.1,h.2⟩)
  exact (componentSets_restrictAlong K p Z).mpr (by rw [eq]; exact he)

/-- Below the almost disjointness number, component density suffices
for ordinary positive selection under every finite-to-one pullback. -/
theorem ordinary_selection_of_density {θ : Cardinal.{0}} (hp : FiniteToOne p)
    (lt : θ < almostDisjointnessNumber)
    (dense : ∀ D : Set ℕ, D.Infinite → ∃ E ⊆ D, E.Infinite ∧ E ∈ componentSets K) :
    PositiveSelection (fun i => (K i).restrictAlong p) (PcfProject.Ideal.finiteSet ℕ) T θ := by
  intro A ha bound _ _ pos
  rw [generatedMod_fin] at pos ⊢
  have few : #(traces A T) < almostDisjointnessNumber :=
    (mk_le_mk_of_subset (show traces A T ⊆ A from fun _ h => h.1)).trans_lt (bound.trans_lt lt)
  obtain ⟨Z,sub,inf,orth,_,mem⟩ := orthogonal_selection_of_density hp dense ha pos few
  exact ⟨Z,sub,orthogonal_positive inf orth,mem⟩

end InfinitaryCombinatorics.MADTheory
