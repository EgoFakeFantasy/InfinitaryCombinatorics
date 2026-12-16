import InfinitaryCombinatorics.PCF.SpectralSingular
import InfinitaryCombinatorics.PCF.PpWidthStability

/-!
# Spectral nesting under local short jumps

At countable cofinality, the hypothesis below is about the ordinary
pseudopower, not an arbitrary-width pseudopower. The width reduction is
necessary if the original product has uncountably many coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}}

/-- If strong nesting fails, then at an actual singular aleph fixed
point approached by the factors either the cofinality is uncountable
or the ordinary pseudopower crosses the whole countable index jump. -/
theorem spectral_jump_of_failure (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hn : ¬ HasSpectralSystem a) :
    ∃ μ, FactorLimit a μ ∧ μ.IsSingular ∧ ℵ_ μ.ord = μ ∧
      (ℵ₀ < μ.ord.cof ∨ ℵ_ (μ.ord + (Order.succ ℵ₀).ord) ≤ pseudopower μ) := by
  obtain ⟨μ,τ,U,hu,he,hc,hl,hg,ha,_,hs⟩ := spectralIdeal_first_limit hr hp hn
  have hm := hg.1
  refine ⟨μ,hl,hm,ha,or_iff_not_imp_left.mpr fun h => ?_⟩
  have cf := le_antisymm (le_of_not_gt h)
    (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have hw := Order.lt_succ_iff.mpr (cf.ge.trans hl.cof_le)
  have hω := cf.ge.trans_lt hm.cof_ord_lt
  by_contra! hshort
  have eq := ppGammaStrict_cof hm
  rw [cf] at eq
  have hj := eq.trans_lt hshort
  have hh := (gamma_iff_of_short_jump hm ha isRegular_aleph0 cf.ge cf.le hω hw hj).mp hg
  have upper := hh.le_pp.trans_lt hj
  have lower := spectralIdeal_jump hr hp hm cf ha (hl.size hp).2 hu he hc hg.2.1.le hs
  exact upper.not_ge ((aleph_le_aleph.mpr (add_le_add le_rfl
    (ord_le_ord.mpr (Order.succ_le_succ hm.aleph0_le)))).trans lower)

/-- Countable products only require local short jumps at the actual
aleph fixed point limits of their factors. -/
theorem spectral_of_local_short_jump [Countable I] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i)
    (h : ∀ μ, FactorLimit a μ → μ.IsSingular → ℵ_ μ.ord = μ →
      pseudopower μ < ℵ_ (μ.ord + (Order.succ ℵ₀).ord)) :
    HasSpectralSystem a := by
  by_contra hn
  obtain ⟨μ,hl,hm,ha,hb⟩ := spectral_jump_of_failure hr hp hn
  exact hb.elim (hl.cof_le.trans (mk_le_aleph0_iff.mpr inferInstance)).not_gt
    (h μ hl hm ha).not_ge

end InfinitaryCombinatorics.PCF
