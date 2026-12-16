import InfinitaryCombinatorics.PCF.BoundedRepresentation
import InfinitaryCombinatorics.PCF.GammaReduction

/-!
# Cofinality-complete reduction on a closed base

A single eventual closure assumption suffices for every represented
label. First reduce the width, then normalize the ideal when the
cofinality is uncountable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Simultaneously lower the width to the minimum possible and raise
completeness to cofinality; the represented label stays fixed. -/
theorem EventuallyGammaClosed.cofinal_core
    (cl : EventuallyGammaClosed μ θ ℵ₀) (reg : θ.IsRegular)
    (lt : θ < μ) (cf : μ.ord.cof < θ)
    (rep : GammaRepresentable μ θ ℵ₀ ν) :
    GammaRepresentable μ (Order.succ μ.ord.cof) μ.ord.cof ν := by
  have hm := rep.1
  have narrow := (cl.spectrum_iff lt reg isRegular_aleph0 cf).mp rep
  rcases (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le.eq_or_lt with e|gt
  · exact narrow.mono le_rfl e.ge
  have h := (gammaRepresentable_aleph0_iff hm hm.cof_ord_lt).mp narrow
  obtain ⟨ξ,low,closed⟩ := cl
  obtain ⟨c,bc⟩ := h.by_bounded hm gt le_rfl hm.cof_ord_lt
    ⟨max ξ μ.ord.cof,max_lt low hm.cof_ord_lt,fun ρ left right s size => by
      obtain ⟨l,r⟩ := max_lt_iff.mp left
      rw [← ppGammaStrict_aleph0 s r]
      exact (ppGammaStrict_mono ρ (Order.succ_le_iff.mpr cf) le_rfl).trans_lt
        (closed ρ l right s (isRegular_cof (isSuccLimit_ord s.aleph0_le)).aleph0_le
          (size.trans_lt cf))⟩
  exact bc.gamma hm

end InfinitaryCombinatorics.PCF
