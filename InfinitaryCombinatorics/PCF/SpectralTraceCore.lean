import InfinitaryCombinatorics.PCF.SpectralCofinalCore
import InfinitaryCombinatorics.PCF.SpectralTraceJump

/-!
# One closed core for the entire first cohort

When a base is not itself eventually closed, the same conclusion
holds on a cofinal collection of strictly smaller closed bases.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- All actual first labels at the cut share their core. -/
def TraceCore (a : I → Cardinal.{u}) (μ δ : Cardinal.{u}) : Prop :=
  δ.IsSingular ∧ #I < δ ∧ δ.ord.cof ≤ #I ∧ δ ≤ μ ∧
    EventuallyGammaClosed δ (Order.succ #I) ℵ₀ ∧
    ∀ ν, FirstTrace a μ ν →
      GammaRepresentable δ (Order.succ δ.ord.cof) δ.ord.cof ν

/-- This is spectrum reduction, not just comparison of pseudopowers. -/
theorem FactorLimit.trace_core (hl : FactorLimit a μ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ξ) (hξ : ξ < μ) : ∃ δ, ξ < δ ∧ TraceCore a μ δ := by
  have hm := hl.singular hr hp
  have cf := hl.cof_le.trans_lt (Order.lt_succ _)
  have lo := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have lt := hm.isSuccLimit.succ_lt (hl.size hp).2
  have reg := isRegular_succ (lo.trans hl.cof_le)
  by_cases h : EventuallyGammaClosed μ (Order.succ #I) ℵ₀
  · exact ⟨μ,hξ,hm,(hl.size hp).2,hl.cof_le,le_rfl,h,fun ν p =>
      h.cofinal_core reg lt cf (p.representation hr hp hl)⟩
  obtain ⟨δ,⟨s,_,bound,l,r,cl,all⟩,high⟩ :=
    (pseudopower_dichotomy hm lt reg lo cf).mp h ξ hξ
  exact ⟨δ,high,s,(Order.lt_succ _).trans l,Order.lt_succ_iff.mp bound,
    r.le,cl,fun ν p => cl.cofinal_core reg l bound
      ((all ν).mp (p.representation hr hp hl)).2⟩

end InfinitaryCombinatorics.PCF
