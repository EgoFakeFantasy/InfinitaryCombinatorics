import InfinitaryCombinatorics.MAD.UniversalSelection

/-!
# Applying selection to the old members active on one domain

The old family can be arbitrarily large. Only members meeting the
current domain positively need to be counted and assigned to components.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type} {K : ι → SetIdeal ℕ} {J : SetIdeal ℕ}
  {θ : Cardinal.{0}} {A : Set (Set ℕ)} {T : Set ℕ} {p : ℕ → ℕ}

/-- Restrict the positive traces to T. All other old members contribute
only base-small sets after localization. -/
theorem PositiveSelection.local_traces (h : PositiveSelection K J T θ)
    (hj : Admissible J) (ha : ADFamily A)
    (bound : #{a ∈ A | Positive J (a ∩ T)} ≤ θ)
    (assign : ∀ a ∈ A, Positive J (a ∩ T) → a ∩ T ∈ componentSets K)
    (pos : Positive (generatedMod J A) T) :
    ∃ Z ⊆ T, Positive (generatedMod J A) Z ∧ Z ∈ componentSets K := by
  let B := {a ∈ A | Positive J (a ∩ T)}
  let F := (fun a => a ∩ T) '' B
  have ad : ADFamily F := by
    constructor
    · rintro _ ⟨a,m,rfl⟩ fin
      exact m.2 (hj.finite_small fin)
    rintro _ ⟨a,ma,rfl⟩ _ ⟨b,mb,rfl⟩ ne
    exact (ha.2 a ma.1 b mb.1 (fun eq => ne (congrArg (· ∩ T) eq))).subset
      fun _ m => ⟨m.1.1,m.2.1⟩
  have le : PcfProject.Ideal.Le (generatedMod J F) (generatedMod J A) := by
    refine generatedMod_le_iff.mpr ⟨le_generatedMod _ _,?_⟩
    rintro _ ⟨a,ma,rfl⟩
    exact (generatedMod J A).subset_small (generatedMod_mem J ma.1) fun _ m => m.1
  have loc : PcfProject.Ideal.Le (generatedMod J A) ((generatedMod J F).localize (· ∈ T)) := by
    refine generatedMod_le_iff.mpr ⟨fun _ small => le_generatedMod _ _ _
      (J.subset_small small fun _ m => m.1),?_⟩
    intro a ma
    by_cases sm : J.Small (· ∈ (a ∩ T : Set ℕ))
    · exact le_generatedMod _ _ _ sm
    change (generatedMod J F).Small (· ∈ (a ∩ T : Set ℕ))
    exact generatedMod_mem J ⟨a,⟨ma,sm⟩,rfl⟩
  obtain ⟨Z,sub,hz,mem⟩ := h F ad (mk_image_le.trans bound)
    (by rintro _ ⟨_,_,rfl⟩; exact inter_subset_right)
    (by rintro _ ⟨a,m,rfl⟩ _; exact assign a m.1 m.2) (fun small => pos (le _ small))
  exact ⟨Z,sub,fun small => hz ((generatedMod J F).subset_small (loc _ small)
    fun _ m => ⟨m,sub m⟩),mem⟩

theorem UniversalSelection.width (h : UniversalSelection K θ)
    (hp : FiniteToOne p) {C : ℕ → Set ℕ} (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (ha : ADFamily A)
    (bound : #{a ∈ A | Positive (blockWidth C) (a ∩ T)} ≤ θ)
    (assign : ∀ a ∈ A, Positive (blockWidth C) (a ∩ T) → p '' (a ∩ T) ∈ componentSets K)
    (pos : Positive (generatedMod (blockWidth C) A) T) :
    ∃ Z ⊆ T, Positive (generatedMod (blockWidth C) A) Z ∧ p '' Z ∈ componentSets K := by
  have proper : (blockWidth C).IsProper := fun all => pos
    (le_generatedMod _ _ _ ((blockWidth C).subset_small all fun _ _ => trivial))
  obtain ⟨Z,inc,large,mem⟩ := ((h p hp T).2 C hc dis).local_traces
    (blockWidth_admissible proper) ha bound
    (fun a ma pos => (componentSets_restrictAlong K p _).mpr (assign a ma pos)) pos
  exact ⟨Z,inc,large,(componentSets_restrictAlong K p Z).mp mem⟩

end InfinitaryCombinatorics.MADTheory
