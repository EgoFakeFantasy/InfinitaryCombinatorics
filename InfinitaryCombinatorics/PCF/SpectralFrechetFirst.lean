import InfinitaryCombinatorics.PCF.SpectralFrechetDemand

/-!
# First Fréchet origins characterize the paid levels

Only the least level for each distinct rank is counted. A rank
admitting arbitrarily many other representations is still charged
once.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- First appearance of the value on an increasing countable
sequence chosen from the original factors. -/
def FirstFrechetOrigin (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  FrechetOrigin a μ ν ∧ ∀ θ < μ, ¬ FrechetOrigin a θ ν

/-- Minimality runs over levels, not over witnesses at a given level. -/
theorem demandLevel_iff_first_origin
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) :
    DemandLevel a μ ν ↔ FirstFrechetOrigin a μ ν := by
  constructor
  · intro h
    exact ⟨h.origin hr hp sep,fun θ l u => h.2 θ l (u.demand hr hp)⟩
  intro h
  refine ⟨h.1.demand hr hp,fun θ l u => ?_⟩
  obtain ⟨ρ,t,first⟩ := Cardinal.lt_wf.has_min {ρ | DiagonalDemand a ρ ν} ⟨θ,u⟩
  have level : DemandLevel a ρ ν := ⟨t,fun β low p => first β p low⟩
  exact h.2 ρ ((le_of_not_gt (first θ u)).trans_lt l) (level.origin hr hp sep)

/-- Excess at a single countable-cofinality fixed point. All values
are represented by genuine Fréchet axes at that same first point. -/
theorem spectral_first_origin_excess
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (bad : ¬ HasSpectralSystem a) :
    ∃ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ ∧ μ < #I ^ ℵ₀ ∧
      lift.{u+1} μ < #{ν // FirstFrechetOrigin a μ ν} := by
  obtain ⟨μ,live,cf,lt,large⟩ := spectral_excess_of_failure hr hp sep bad
  have eq : DemandLevel a μ = FirstFrechetOrigin a μ :=
    funext fun _ => propext (demandLevel_iff_first_origin hr hp sep)
  rw [eq] at large
  exact ⟨μ,live,cf,lt,large⟩

/-- The only remaining width check is at countable cofinality
below the countable power of the original index cardinal. -/
theorem spectral_of_first_origins
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (width : ∀ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ → μ < #I ^ ℵ₀ →
      #{ν // FirstFrechetOrigin a μ ν} ≤ lift.{u+1} μ) :
    HasSpectralSystem a := by
  by_contra bad
  obtain ⟨μ,hμ,cf,lt,x⟩ := spectral_first_origin_excess hr hp sep bad
  exact x.not_ge (width μ hμ cf lt)

end InfinitaryCombinatorics.PCF
