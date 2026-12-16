import InfinitaryCombinatorics.PCF.SpectralTraceCount

/-!
# A common countable-cofinality obstruction

The same singular level carries too many different true Fréchet
values. The witnesses are countable restrictions of the original
family, not alternate representations using new factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A single singular fixed point of cofinality omega witnesses
the excess, strictly below the countable power of the index size. -/
theorem spectral_excess_of_failure
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (bad : ¬ HasSpectralSystem a) :
    ∃ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ ∧ μ < #I ^ ℵ₀ ∧
      lift.{u+1} μ < #{ν // DemandLevel a μ ν} := by
  by_contra! no
  apply bad
  apply spectral_of_demand_levels hr hp sep
  intro μ hμ _
  by_contra! wide
  obtain ⟨⟨ν,h⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt wide).ne'
  exact wide.not_ge (no μ hμ (h.omega hr hp sep)
    (lift_lt.mp (wide.trans_le (demand_count hr hp sep μ))))

/-- No hypothesis on the widths at any other fixed points. -/
theorem spectral_of_countable_power
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (bound : ∀ μ ∈ FixedFrontier a, μ.ord.cof = ℵ₀ → #I ^ ℵ₀ ≤ μ) :
    HasSpectralSystem a := by
  by_contra bad
  obtain ⟨μ,hμ,cf,lt,_⟩ := spectral_excess_of_failure hr hp sep bad
  exact lt.not_ge (bound _ hμ cf)

end InfinitaryCombinatorics.PCF
