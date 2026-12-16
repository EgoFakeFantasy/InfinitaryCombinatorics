import InfinitaryCombinatorics.PCF.SpectralWideCut

/-!
# Finite assembly at exceptional cuts

The ordinary ranks are handled all at once. Only the exceptional
cuts have to be combined one by one.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A finite list of exceptional cuts. No cardinality restriction on
their full spectra is imposed here. -/
theorem reserve_of_wide (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hi : ℵ₀ ≤ #I) (finite : {μ | WideTrace a μ}.Finite)
    (handles : ∀ μ, WideTrace a μ → SpectralReserve a {ν | FirstTrace a μ ν}) :
    SpectralReserve a {ν | Possible a ν} := by
  let ordinary := {ν | ν ∈ range a ∨ ∃ μ, FactorLimit a μ ∧ ¬WideTrace a μ ∧
    FirstTrace a μ ν}
  have base : SpectralReserve a ordinary := by
    apply (ordinary_book hr hp).reserve hr hp hi
    rintro ν (⟨i,rfl⟩|⟨μ,_,_,birth⟩)
    · exact possible_coordinate a hr i
    exact birth.possible hr
  let F (D : Set Cardinal.{u}) := ordinary ∪ {ν | ∃ μ ∈ D, FirstTrace a μ ν}
  have step (D : Set Cardinal.{u}) (fin : D.Finite) (sub : D ⊆ {μ | WideTrace a μ}) :
      SpectralReserve a (F D) := by
    induction D,fin using Set.Finite.induction_on with
    | empty => exact base.mono (by simp [F])
    | @insert μ D _ _ ih =>
      refine ((ih (fun θ h => sub (mem_insert_of_mem _ h))).union
        (handles μ (sub (mem_insert _ _))) hr hp).mono ?_
      rintro ν (h|⟨χ,h,birth⟩)
      · exact Or.inl (Or.inl h)
      rcases mem_insert_iff.mp h with rfl|p
      · exact Or.inr birth
      exact Or.inl (Or.inr ⟨χ,p,birth⟩)
  apply (step _ finite Subset.rfl).mono
  intro ν p
  by_cases h : ν ∈ range a
  · exact Or.inl (Or.inl h)
  obtain ⟨μ,lim,birth⟩ := Possible.first_trace p hr hp h
  by_cases w : WideTrace a μ
  · exact Or.inr ⟨μ,w,birth⟩
  exact Or.inl (Or.inr ⟨μ,lim,w,birth⟩)

end InfinitaryCombinatorics.PCF
