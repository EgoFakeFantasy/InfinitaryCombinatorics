import InfinitaryCombinatorics.PCF.SpectralCoreJump

/-!
# Localizing failure of regular separation

The regular accumulation belongs to the same first cohort at all
the smaller closed cores.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A single first cohort is cofinal at the regular obstruction;
all its cofinality-complete representations retain this threshold. -/
theorem spectral_core_accumulation
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : ¬ RankBound {ν | Possible a ν}) :
    ∃ θ, θ.IsRegular ∧ Order.IsSuccLimit θ ∧
      ∃ μ < θ, FactorLimit a μ ∧ μ.IsSingular ∧ ℵ_ μ.ord = μ ∧
        RankLimit {ν | FirstTrace a μ ν} θ ∧
        ∀ ξ < μ, ∃ δ, ξ < δ ∧ TraceCore a μ δ ∧ ℵ_ δ.ord = δ ∧
          θ ≤ ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof := by
  unfold RankBound at bad
  push Not at bad
  obtain ⟨θ,reg,fail⟩ := bad
  have hit : RankLimit {ν | Possible a ν} θ := by
    intro ρ lt
    obtain ⟨ν,p,u,l⟩ := fail ρ lt
    exact ⟨ν,p,l,u⟩
  have lim : Order.IsSuccLimit θ := by
    refine ⟨?_,?_⟩
    · exact not_isMin_of_lt reg.pos
    intro ρ lt
    obtain ⟨ν,_,l,u⟩ := hit ρ lt.1
    exact lt.2 l u
  obtain ⟨μ,hl,small,cof⟩ := hit.trace hr hp reg
  have wide := cof.large reg small
  refine ⟨θ,reg,lim,μ,small,hl,hl.singular hr hp,first_trace_fixed hr hp hl wide.le,
    cof,fun ξ lt => ?_⟩
  obtain ⟨δ,up,h⟩ := hl.trace_core hr hp ξ lt
  refine ⟨δ,up,h,(h.jump hl hr hp wide).1,?_⟩
  by_contra! below
  obtain ⟨ν,p,gt,_⟩ := cof _ below
  exact gt.not_ge (h.2.2.2.2.2 _ p).le_pp

end InfinitaryCombinatorics.PCF
