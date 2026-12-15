import InfinitaryCombinatorics.PCF.SpectrumSamples

/-!
# Width stabilization below a short interval of successors

Shelah, Sh:E12, Note 6.12, first implication. We prove equality of the
represented spectra, not only their suprema. The regular σ version below
keeps the same σ on both sides; it is not the mixed formula.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ σ θ κ τ : Cardinal.{u}} {α : Ordinal.{u}}

/-- An explicit enumeration in the original universe even for an
interval of cardinals living in the successor universe. -/
theorem interval_list_of_short_jump (hθ : ℵ₀ ≤ θ) (hl : ℵ_ α ≤ τ)
    (hh : τ < ℵ_ (α + (Order.succ θ).ord)) :
    ∃ l : Point θ → Cardinal.{u}, ∀ ν, ℵ_ α ≤ ν → ν ≤ τ → ν ∈ range l := by
  classical
  obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans hl)
  have hsub := Ordinal.add_sub_cancel_of_le (aleph_le_aleph.mp (hl.trans_eq hβ.symm))
  have hlt : β - α < (Order.succ θ).ord := by
    apply (add_lt_add_iff_left α).mp
    rw [hsub]
    exact aleph_lt_aleph.mp (hβ.trans_lt hh)
  let D := (Order.succ (β - α)).ToType
  have hD : #D ≤ θ := by
    unfold D
    rw [mk_toType,← Order.lt_succ_iff,← lt_ord]
    exact (isSuccLimit_ord (hθ.trans (Order.le_succ _))).succ_lt hlt
  obtain ⟨e⟩ := (show Nonempty (D ↪ Point θ) from hD.trans_eq (mk_ord_toType _).symm)
  let f (x : D) := ℵ_ (α + (Ordinal.ToType.mk.symm x).val)
  refine ⟨Function.extend e f (fun _ => τ),fun ν hν hn => ?_⟩
  obtain ⟨γ,hγ⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans hν)
  have he := Ordinal.add_sub_cancel_of_le (aleph_le_aleph.mp (hν.trans_eq hγ.symm))
  have hb : γ - α ≤ β - α := by
    apply (add_le_add_iff_left α).mp
    rw [he,hsub]
    exact aleph_le_aleph.mp (hγ.trans_le (hn.trans_eq hβ.symm))
  let x : D := Ordinal.ToType.mk ⟨γ - α,Order.lt_succ_of_le hb⟩
  refine ⟨e x,?_⟩
  simp only [e.injective.extend_apply,f,x,OrderIso.symm_apply_apply,he,hγ]

/-- The short-jump criterion for fixed completeness.
κ here is a strict cutoff; it is not assumed regular. -/
theorem gamma_iff_of_short_jump (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hs : σ.IsRegular) (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (ht : θ < μ) (hw : θ < κ)
    (hj : ppGammaStrict μ (Order.succ θ) σ < ℵ_ (α + (Order.succ θ).ord)) :
    GammaRepresentable μ κ σ τ ↔ GammaRepresentable μ (Order.succ θ) σ τ := by
  have hθ' : ℵ₀ ≤ θ := (hs.aleph0_le.trans hσ).trans hθ
  have hl := ppGammaStrict_lower hm hσ (hθ.trans_lt (Order.lt_succ _))
  obtain ⟨l,h⟩ := interval_list_of_short_jump hθ'
    (ha.le.trans ((Order.le_succ _).trans hl)) hj
  exact gamma_iff_of_short_spectrum hm hs hσ hθ ht hw (l := l)
    (fun _ hν => h _ (ha.le.trans hν.2.1.le) hν.le_pp)

/-- Equality of the strict Γ pseudopowers with the same σ. -/
theorem ppGammaStrict_eq_of_short_jump (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hs : σ.IsRegular) (hσ : σ ≤ μ.ord.cof) (hθ : μ.ord.cof ≤ θ)
    (ht : θ < μ) (hw : θ < κ)
    (hj : ppGammaStrict μ (Order.succ θ) σ < ℵ_ (α + (Order.succ θ).ord)) :
    ppGammaStrict μ κ σ = ppGammaStrict μ (Order.succ θ) σ := by
  simp only [ppGammaStrict,gamma_iff_of_short_jump hm ha hs hσ hθ ht hw hj]

/-- Equality for all ordinary witnesses in Sh:E12, Note 6.12:
κ and θ are now the inclusive parameters of `Represented`. -/
theorem represented_iff_of_short_jump (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hθ : μ.ord.cof ≤ θ) (hk : θ ≤ κ) (hκ : κ < μ)
    (hj : ppAt μ θ < ℵ_ (α + (Order.succ θ).ord)) :
    Represented μ κ τ ↔ Represented μ θ τ := by
  have hσ := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  have ht := hk.trans_lt hκ
  rw [← gammaRepresentable_aleph0_iff hm hκ,← gammaRepresentable_aleph0_iff hm ht]
  exact gamma_iff_of_short_jump hm ha isRegular_aleph0 hσ hθ ht
    (Order.lt_succ_iff.mpr hk)
    ((ppGammaStrict_aleph0 hm ht).trans_lt hj)

/-- Shelah, Sh:E12, Note 6.12, first implication. In particular neither
μ nor the indexing bound θ needs to be a strong limit. -/
theorem ppAt_eq_of_short_jump (hm : μ.IsSingular) (ha : ℵ_ α = μ)
    (hθ : μ.ord.cof ≤ θ) (hk : θ ≤ κ) (hκ : κ < μ)
    (hj : ppAt μ θ < ℵ_ (α + (Order.succ θ).ord)) :
    ppAt μ κ = ppAt μ θ := by
  simp only [ppAt,represented_iff_of_short_jump hm ha hθ hk hκ hj]

end InfinitaryCombinatorics.PCF
