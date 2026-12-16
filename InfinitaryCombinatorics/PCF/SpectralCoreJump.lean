import InfinitaryCombinatorics.PCF.SpectralTraceFixedCore

/-!
# Cofinality-complete jumps at closed fixed cores

If there are too many labels at one cut, a single core witnesses
the entire jump even when the original width was much larger.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Retain the larger cut μ in the ordinal jump even when the common
representation has moved to a smaller cardinal δ. -/
theorem TraceCore.jump (h : TraceCore a μ δ)
    (lim : FactorLimit a μ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (wide : lift.{u+1} μ < #{ν // FirstTrace a μ ν}) :
    ℵ_ δ.ord = δ ∧ ℵ_ (μ.ord + (Order.succ μ).ord) ≤
      ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof := by
  have fixed := first_trace_fixed hr hp lim wide.le
  refine ⟨h.fixed ((lift_le.mpr h.2.2.2.1).trans_lt wide),?_⟩
  by_contra! short
  obtain ⟨⟨ν,p⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt wide).ne'
  have low := fixed.le.trans (p.1.le.trans (h.2.2.2.2.2 _ p).le_pp)
  obtain ⟨f,hit⟩ := interval_list_of_short_jump (lim.singular hr hp).aleph0_le low short
  have sub : {ν | FirstTrace a μ ν} ⊆ range f :=
    fun ν t => hit ν (fixed.le.trans t.1.le) (h.2.2.2.2.2 _ t).le_pp
  have size := mk_range_le_lift (f := f)
  rw [lift_id'.{u,u+1},mk_ord_toType] at size
  exact wide.not_ge ((mk_le_mk_of_subset sub).trans size)

/-- Every failure has the same wide first cohort represented in full
at closed fixed cores arbitrarily high through its base. -/
theorem spectral_core_jump
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (bad : ¬ HasSpectralSystem a) :
    ∃ μ, FactorLimit a μ ∧ μ.IsSingular ∧ ℵ_ μ.ord = μ ∧
      lift.{u+1} μ < #{ν // FirstTrace a μ ν} ∧
      ∀ ξ < μ, ∃ δ, ξ < δ ∧ TraceCore a μ δ ∧ ℵ_ δ.ord = δ ∧
        ℵ_ (μ.ord + (Order.succ μ).ord) ≤
          ppGammaStrict δ (Order.succ δ.ord.cof) δ.ord.cof := by
  obtain ⟨μ,lim,s,fixed,wide,_⟩ := spectral_trace_jump hr hp bad
  refine ⟨μ,lim,s,fixed,wide,fun ξ lt => ?_⟩
  obtain ⟨δ,up,h⟩ := lim.trace_core hr hp ξ lt
  exact ⟨δ,up,h,h.jump lim hr hp wide⟩

end InfinitaryCombinatorics.PCF
