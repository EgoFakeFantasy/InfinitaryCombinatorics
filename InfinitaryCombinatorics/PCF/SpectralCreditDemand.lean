import InfinitaryCombinatorics.PCF.SpectralUpperCredits

/-!
# Demands not settled by individual credits

The residual demand is taken after arbitrary predetermined credits. A
single rank witnesses the large residual simultaneously for all its
generators, not only for the witnesses used to choose the credits.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Proper high ranks at which no generator reduces the trace outside
a common list to size strictly below the cut. -/
def spectralDebts (a : I → Cardinal.{u}) (μ : Cardinal.{u}) (P : Set Cardinal.{u}) :
    Set Cardinal.{u} :=
  {ν | Possible a ν ∧ μ < ν ∧ (∃ τ, Possible a τ ∧ ν < τ) ∧
    ∀ S, Generates a ν S → lift.{u+1} μ ≤ #↥(upperTrace a μ S \ P : Set _)}

/-- A demand that survives both a common list and finitely many
assignments per label. -/
theorem spectral_credit_demand
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (bad : ¬ HasSpectralSystem a) (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (D : Cardinal.{u} → Set Cardinal.{u}) (fin : FiniteCredits D) :
    ∃ ν ∈ spectralDebts a μ P, ∀ S, Generates a ν S →
      lift.{u+1} μ ≤ #↥(upperTrace a μ S \ (P ∪ D ν) : Set _) := by
  have h := mt (spectral_of_upper_credits hr hp sep hpre old P pay D fin) bad
  push Not at h
  obtain ⟨ν,hn,high,top,many⟩ := h
  exact ⟨ν,⟨hn,high,top,fun S hs => (many S hs).trans
    (mk_le_mk_of_subset (show upperTrace a μ S \ (P ∪ D ν) ⊆ upperTrace a μ S \ P from
      fun _ p => ⟨p.1,fun h => p.2 (Or.inl h)⟩))⟩,many⟩

end InfinitaryCombinatorics.PCF
