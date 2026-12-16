import InfinitaryCombinatorics.PCF.SpectralCoreSeparation
import InfinitaryCombinatorics.PCF.SpectralRemoteJump

/-!
# Full nesting from two local tests

Neither test assumes a bound on the total number of possible
cofinalities or on the number of singular fixed points. The two
tests concern different kinds of cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- To prevent regular accumulation it suffices to control some tail
of the closed bases below each actual fixed cut. The bound may
depend on the base and the regular threshold. -/
theorem rankBound_of_closed_bases
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (safe : ∀ θ : Cardinal.{u}, θ.IsRegular → Order.IsSuccLimit θ →
      ∀ μ < θ, FactorLimit a μ → ℵ_ μ.ord = μ →
        ∃ ξ < μ, ∀ δ, ξ < δ → δ ≤ μ → δ.IsSingular → ℵ_ δ.ord = δ →
          #I < δ → δ.ord.cof ≤ #I → EventuallyGammaClosed δ (Order.succ #I) ℵ₀ →
            ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof < θ) :
    RankBound {ν | Possible a ν} := by
  by_contra bad
  obtain ⟨θ,r,l,μ,u,hl,_,fix,_,all⟩ := spectral_core_accumulation hr hp bad
  obtain ⟨ξ,low,cap⟩ := safe θ r l μ u hl fix
  obtain ⟨δ,up,⟨s,sz,cf,le,c,_⟩,eq,big⟩ := all ξ low
  exact (cap δ up le s eq sz cf c).not_ge big

/-- Without an a priori separation hypothesis or a bound on the
number of fixed points, two local tests suffice: regular-limit
safety at closed bases, and counts only at remote levels. -/
theorem spectral_of_cores_and_levels
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (safe : ∀ θ : Cardinal.{u}, θ.IsRegular → Order.IsSuccLimit θ →
      ∀ μ < θ, FactorLimit a μ → ℵ_ μ.ord = μ →
        ∃ ξ < μ, ∀ δ, ξ < δ → δ ≤ μ → δ.IsSingular → ℵ_ δ.ord = δ →
          #I < δ → δ.ord.cof ≤ #I → EventuallyGammaClosed δ (Order.succ #I) ℵ₀ →
            ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof < θ)
    (width : ∀ μ ∈ FixedFrontier a, #{ν // RemoteLevel a μ ν} ≤ lift.{u+1} μ) :
    HasSpectralSystem a :=
  spectral_of_remote_levels hr hp (rankBound_of_closed_bases hr hp safe) width

/-- An independent single condition: use the larger original cut in
the jump bound, but only ordinary width and cofinality completeness
at eventually closed bases. -/
theorem spectral_of_closed_cores
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (small : ∀ μ, FactorLimit a μ → ℵ_ μ.ord = μ →
      ∃ ξ < μ, ∀ δ, ξ < δ → δ ≤ μ → δ.IsSingular → ℵ_ δ.ord = δ →
        #I < δ → δ.ord.cof ≤ #I → EventuallyGammaClosed δ (Order.succ #I) ℵ₀ →
          ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof <
            ℵ_ (μ.ord + (Order.succ μ).ord)) :
    HasSpectralSystem a := by
  by_contra bad
  obtain ⟨μ,hl,_,fix,_,all⟩ := spectral_core_jump hr hp bad
  obtain ⟨ξ,low,cap⟩ := small μ hl fix
  obtain ⟨δ,up,⟨s,sz,cf,le,c,_⟩,eq,big⟩ := all ξ low
  exact (cap δ up le s eq sz cf c).not_ge big

end InfinitaryCombinatorics.PCF
