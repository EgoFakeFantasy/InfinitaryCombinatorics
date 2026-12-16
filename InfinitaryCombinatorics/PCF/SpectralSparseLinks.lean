import InfinitaryCombinatorics.PCF.SpectralDisjointCredits

/-!
# Spectral systems from sparse links between proper demands

A direct positive criterion that permits traces of arbitrary cardinality.
The smallness assumption is only on their pairwise intersections away
from the common exception list.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Uniformly bounded intersections suffice. In particular neither
the upper trace of a proper generator nor the spectrum of the entire
family has to be bounded by μ. -/
theorem spectral_of_sparse_links (hμ : ℵ₀ ≤ μ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (W : Cardinal.{u} → Set I) (hW : ∀ ν ∈ spectralDebts a μ P, Generates a ν (W ν))
    (count : #(spectralDebts a μ P) ≤ lift.{u+1} μ)
    (links : ∀ ν ∈ spectralDebts a μ P, ∃ χ < μ,
      ∀ ρ ∈ spectralDebts a μ P, ρ ≠ ν →
        #↥((upperTrace a μ (W ν) ∩ upperTrace a μ (W ρ)) \ P : Set _) ≤ lift.{u+1} χ) :
    HasSpectralSystem a := by
  classical
  let A (ν : Cardinal.{u}) := upperTrace a μ (W ν) \ P
  obtain ⟨C,finite,cost⟩ := disjoint_spectral_credits hμ _ count A (by
    intro ν h
    obtain ⟨χ,lt,cap⟩ := links ν h
    refine ⟨χ,lt,fun ρ p q => (mk_le_mk_of_subset ?_).trans (cap ρ p q)⟩
    exact fun _ t => ⟨⟨t.1.1,t.2.1⟩,t.1.2⟩)
  by_contra bad
  obtain ⟨ν,h,large⟩ := spectral_credit_demand hr hp sep hpre old bad P pay C finite
  apply (cost ν h).not_ge
  have sub : upperTrace a μ (W ν) \ (P ∪ C ν) ⊆ A ν \ C ν := fun _ t =>
    ⟨⟨t.1,fun e => t.2 (Or.inl e)⟩,fun e => t.2 (Or.inr e)⟩
  exact (large _ (hW _ h)).trans (mk_le_mk_of_subset sub)

end InfinitaryCombinatorics.PCF
