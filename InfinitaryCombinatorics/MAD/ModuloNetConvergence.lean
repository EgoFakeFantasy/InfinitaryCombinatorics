import InfinitaryCombinatorics.MAD.PositiveNetTraces

/-!
# Positive convergence using bounded finite sets

Use the cluster point for the whole generated ideal. If only finitely
many generators support convergence to this particular point, remove
them before applying the base selection theorem. Otherwise finite
packets drawn from increasingly many generators give the selection.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Topology

variable {X : Type*} [TopologicalSpace X] {J : SetIdeal ℕ} {A : Set (Set ℕ)}
  {Y : Set ℕ} {u : ℕ → X} {x : X} {C : ℕ → Set ℕ}

/-- A reduction at a specified point. Neither countable compactness nor
any cardinal bound on the old family enters this step. -/
theorem ADMod.finite_traces_converge (ha : ADMod J A)
    (base : ∀ B ⊆ Y, (∀ V ∈ 𝓝 x, Positive J (B ∩ u ⁻¹' V)) → ConvergesInside J u B x)
    (cluster : ∀ V ∈ 𝓝 x, Positive (generatedMod J A) (Y ∩ u ⁻¹' V))
    (fin : {a ∈ A | ConvergesInside J u (Y ∩ a) x}.Finite) :
    ConvergesInside (generatedMod J A) u Y x := by
  let F := {a ∈ A | ConvergesInside J u (Y ∩ a) x}
  have sub : F ⊆ A := fun _ h => h.1
  have visits (V) (hv : V ∈ 𝓝 x) : Positive J ((Y \ ⋃₀ F) ∩ u ⁻¹' V) := by
    intro small
    apply cluster V hv
    apply (generatedMod_small _ _ _).mpr
    exact ⟨F,fin,sub,J.subset_small small fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
  obtain ⟨Z,inc,pos,conv⟩ := base _ sdiff_subset visits
  refine ⟨Z,inc.trans sdiff_subset,?_,conv⟩
  intro small
  have covered : supportMod J A Z ⊆ F := by
    rintro a ⟨ma,active⟩
    exact ⟨ma,Z ∩ a,fun _ h => ⟨(inc h.1).1,h.2⟩,active,fun V hv =>
      (conv V hv).subset fun _ h => ⟨h.1.1,h.2⟩⟩
  have rem := (ha.supportMod_subset_iff (s := Z) small fin sub).mp covered
  exact pos (J.subset_small rem fun _ h => ⟨h,(inc h).2⟩)

/-- With the finite net property, every positive cluster point is realized
as an ordinary limit on a positive set, even with overlapping blocks. -/
theorem BoundedFiniteNetSelection.realize_cluster (h : BoundedFiniteNetSelection X)
    (ha : ADMod (blockWidth C) A)
    (cluster : ∀ V ∈ 𝓝 x, Positive (generatedMod (blockWidth C) A) (Y ∩ u ⁻¹' V)) :
    ConvergesInside (generatedMod (blockWidth C) A) u Y x := by
  rcases {a ∈ A | ConvergesInside (blockWidth C) u (Y ∩ a) x}.finite_or_infinite with fin | inf
  · exact ha.finite_traces_converge (fun _ _ => h.width_converges) cluster fin
  exact h.infinite_traces ha inf

variable [CountablyCompactSpace X]

theorem BoundedFiniteNetSelection.modulo_converges (h : BoundedFiniteNetSelection X)
    (ha : ADMod (blockWidth C) A) (hy : Positive (generatedMod (blockWidth C) A) Y)
    (u : ℕ → X) :
    ∃ x, ConvergesInside (generatedMod (blockWidth C) A) u Y x := by
  obtain ⟨x,visits⟩ := ha.generatedMod_cluster hy u (fun _ _ pos => h.blockWidth_cluster pos u)
  exact ⟨x,h.realize_cluster ha visits⟩

theorem BoundedFiniteNetSelection.width_positive_converges (h : BoundedFiniteNetSelection X)
    (ha : ADFamily A) (hy : Positive (generatedMod (blockWidth C) A) Y) (u : ℕ → X) :
    ∃ Z ⊆ Y, Positive (generatedMod (blockWidth C) A) Z ∧
      ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  have proper : (blockWidth C).IsProper := fun sm =>
    hy (le_generatedMod _ _ _ ((blockWidth C).subset_small sm fun _ _ => trivial))
  rw [← generatedMod_active (blockWidth C) A] at hy ⊢
  obtain ⟨x,Z,sub,pos,conv⟩ :=
    h.modulo_converges (adMod_active (blockWidth_admissible proper) ha) hy u
  exact ⟨Z,sub,pos,x,conv⟩

theorem BoundedFiniteNetSelection.ordinary_positive_converges (h : BoundedFiniteNetSelection X)
    (ha : ADFamily A) (hy : Positive (generatedIdeal A) Y) (u : ℕ → X) :
    ∃ Z ⊆ Y, Positive (generatedIdeal A) Z ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  rw [← generatedMod_fin,← blockWidth_univ] at hy ⊢
  exact h.width_positive_converges ha hy u

end InfinitaryCombinatorics.MADTheory
