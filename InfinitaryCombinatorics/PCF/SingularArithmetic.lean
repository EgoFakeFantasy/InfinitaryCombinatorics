import InfinitaryCombinatorics.PCF.GammaReduction
import InfinitaryCombinatorics.PCF.StrictCoverSpectrum

/-!
# Shelah's Strong Hypothesis, pseudopowers and strict coverings

Shelah [Sh:400a §8.1] defines the Strong Hypothesis by pp(μ) = μ⁺
at every singular μ. We first localize the calculation: assuming this
only at smaller singulars of cofinality below θ already makes the
entire Γ(θ,ℵ₀) spectrum at μ equal to the ordinary spectrum there.
The argument uses reduction at eventually closed bases (Eisworth,
*The Pseudopower Dichotomy*, Theorem 3.2.1), with regular successor
cutoffs for individual witnesses. The original θ need not be regular.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} {μ θ σ ρ τ κ : Cardinal.{u}}

/-- Sh:400a §8.1. A proposition, not an axiom. -/
def ShelahStrong : Prop :=
  ∀ μ : Cardinal.{u}, μ.IsSingular → pseudopower μ = Order.succ μ

/-- No hypothesis at μ. Only smaller singulars of relevant cofinality
are tested; even θ = μ is allowed. -/
theorem GammaRepresentable.reduce_of_smaller
    (h : GammaRepresentable μ θ σ τ) (ht : θ ≤ μ) (hs : ℵ₀ ≤ σ)
    (hprev : ∀ ν < μ, ν.IsSingular → ν.ord.cof < θ → pseudopower ν = Order.succ ν) :
    GammaRepresentable μ (Order.succ μ.ord.cof) ℵ₀ τ := by
  induction μ using Cardinal.lt_wf.induction generalizing θ σ τ with
  | ind μ ih =>
    obtain ⟨ρ,hρ,hw⟩ := h.to_gammaRep
    have hm := h.1
    have hl := hρ.trans_le ht
    have hr := isRegular_succ (hs.trans (hw.cof_bounds.1.trans hw.cof_bounds.2))
    have he := hm.isSuccLimit.succ_lt hl
    have hc : EventuallyGammaClosed μ (Order.succ ρ) ℵ₀ := by
      refine ⟨_,he,fun ν hν hu hn _ hi => ?_⟩
      have low : Order.succ ρ ≤ θ := Order.succ_le_iff.mpr hρ
      refine lt_of_le_of_lt ?_ (hm.isSuccLimit.succ_lt hu)
      rw [← hprev ν hu hn (hi.trans_le low),← ppGammaStrict_cof hn]
      refine csSup_le' fun ζ hz => ?_
      exact (ih ν hu hz hν.le le_rfl
        (fun ξ hx hξ hco => hprev ξ (hx.trans hu) hξ (hco.trans_le low))).le_pp
    exact ((hw.representable hm (Order.lt_succ _) hl).mono le_rfl hs).reduce_closed
      he hr isRegular_aleph0 hc

theorem ppGammaStrict_eq_of_smaller (hm : μ.IsSingular) (ht : θ ≤ μ)
    (hhi : μ.ord.cof < θ)
    (hprev : ∀ ν < μ, ν.IsSingular → ν.ord.cof < θ → pseudopower ν = Order.succ ν) :
    ppGammaStrict μ θ ℵ₀ = pseudopower μ := by
  rw [← ppGammaStrict_cof hm]
  exact le_antisymm
    (csSup_le' fun _ hz => (GammaRepresentable.reduce_of_smaller hz ht le_rfl hprev).le_pp)
    (ppGammaStrict_mono μ (Order.succ_le_iff.mpr hhi) le_rfl)

namespace ShelahStrong
variable (h : ShelahStrong.{u})
include h

theorem gamma_iff (hm : μ.IsSingular) (ht : θ ≤ μ) (hs : ℵ₀ ≤ σ) :
    GammaRepresentable μ θ σ τ ↔
      σ ≤ μ.ord.cof ∧ μ.ord.cof < θ ∧ τ = Order.succ μ := by
  constructor
  · intro hw
    have hb := (hw.reduce_of_smaller ht hs (fun ν _ hn _ => h ν hn)).le_pp
    rw [ppGammaStrict_cof hm,h μ hm] at hb
    exact ⟨hw.cof_bounds.1,hw.cof_bounds.2,le_antisymm hb (Order.succ_le_of_lt hw.2.1)⟩
  rintro ⟨hlo,hhi,rfl⟩
  exact GammaRepresentable.succ hm hlo hhi

theorem pp_gamma (hm : μ.IsSingular) (ht : θ ≤ μ) (hs : ℵ₀ ≤ σ)
    (hlo : σ ≤ μ.ord.cof) (hhi : μ.ord.cof < θ) :
    ppGammaStrict μ θ σ = Order.succ μ :=
  le_antisymm (csSup_le' fun _ hz => ((h.gamma_iff hm ht hs).mp hz).2.2.le)
    (ppGammaStrict_lower hm hlo hhi)

theorem represented_iff (hm : μ.IsSingular) (hr : ρ < μ) :
    Represented μ ρ τ ↔ μ.ord.cof ≤ ρ ∧ τ = Order.succ μ := by
  rw [← gammaRepresentable_aleph0_iff hm hr,
    h.gamma_iff hm (Order.succ_le_iff.mpr hr) le_rfl,
    and_iff_right (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le,
    Order.lt_succ_iff]

theorem pp_at (hm : μ.IsSingular) (hl : μ.ord.cof ≤ ρ) (hr : ρ < μ) :
    ppAt μ ρ = Order.succ μ := by
  rw [← ppGammaStrict_aleph0 hm hr]
  exact h.pp_gamma hm (Order.succ_le_iff.mpr hr) le_rfl
    (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
    (Order.lt_succ_iff.mpr hl)

/-- All strict cutoffs are eventually closed, with the cutoff itself
as a valid threshold. -/
theorem closed (hm : μ.IsSingular) (ht : θ < μ) (hs : ℵ₀ ≤ σ) :
    GammaClosedBeyond μ θ σ θ := by
  refine ⟨ht,fun ν hlo hhi hn hl hu => ?_⟩
  rw [h.pp_gamma hn hlo.le hs hl hu]
  exact hm.isSuccLimit.succ_lt hhi

theorem cover (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) {M : Cardinal.{u}} (hb : #X ≤ M)
    (hplus : σ ≤ (#X).ord.cof → (#X).ord.cof ≤ θ → Order.succ #X ≤ M) :
    CoverBound X κ θ σ M := by
  apply cover_of_gamma hk ht hl hs hu hb
  intro ν hν hv τ hw
  obtain ⟨hlo,hhi⟩ := hw.cof_bounds
  have hsing : ν.IsSingular := ⟨hk.trans hν.le,(hhi.trans_lt (ht.trans_lt hν)).ne⟩
  have hθν := ht.trans_lt hν
  have he := ((h.gamma_iff hsing (Order.succ_le_iff.mpr hθν) hu.le).mp
    (hw.representable hsing (Order.lt_succ _) hθν)).2.2
  rw [he]
  rcases hv.eq_or_lt with rfl | h'
  · exact hplus hlo hhi
  exact (Order.succ_le_iff.mpr h').trans hb

/-- Even when κ = θ is a limit cardinal, no single block cutoff
below κ is needed: take the union over smaller test sizes. -/
theorem strict_cover (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) {M : Cardinal.{u}} (hb : #X ≤ M)
    (hplus : σ ≤ (#X).ord.cof → (#X).ord.cof < θ → Order.succ #X ≤ M) :
    StrictCoverBound X κ θ σ M := by
  have h1 := one_lt_aleph0.trans_le hk
  by_cases hθ : θ ≤ ℵ₀
  · refine ⟨range (fun x : X => {x}),mk_range_le.trans hb,?_,fun S hS => ?_⟩
    · rintro _ ⟨x,rfl⟩
      exact (mk_singleton _).trans_lt h1
    exact ⟨(fun x => {x}) '' S,image_subset_range _ _,
      mk_image_le.trans_lt (hS.trans_le (hθ.trans hu.le)),fun x hx =>
        mem_sUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_singleton x⟩⟩
  have hun := lt_of_not_ge hθ
  let b (i : Point θ) := max ℵ₀ (Ordinal.ToType.mk.symm i).val.card
  have hbθ (i) : b i < θ := max_lt hun (lt_ord.mp (Ordinal.ToType.mk.symm i).property)
  have hf (i) : CoverBound X (b i) (b i) σ M :=
    h.cover (le_max_left _ _) le_rfl ((hbθ i).trans (ht.trans_lt hl)) hs hu hb
      (fun hlo hhi => hplus hlo (hhi.trans_lt (hbθ i)))
  unfold CoverBound at hf
  choose P hp hsize hcov using hf
  refine ⟨⋃ i, P i,union_size (hk.trans (hl.le.trans hb))
    ((mk_ord_toType θ).trans_le (ht.trans (hl.le.trans hb))) hp,?_,fun S hS => ?_⟩
  · intro C hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact (hsize i C hi).trans_lt ((hbθ i).trans_le ht)
  let i : Point θ := Ordinal.ToType.mk ⟨(#S).ord,ord_lt_ord.mpr hS⟩
  have hsi : #S ≤ b i := by simp [b,i]
  obtain ⟨F,hF,hf,hc⟩ := hcov i S hsi
  exact ⟨F,hF.trans (subset_iUnion _ i),hf,hc⟩

/-- The covering value is controlled by the cofinality of the
ambient set alone. The covering multiplicity is uncountable here. -/
theorem strict_cov (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hθ : 1 < θ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    strictCov X κ θ σ =
      if σ ≤ (#X).ord.cof ∧ (#X).ord.cof < θ then Order.succ #X else #X := by
  have hc := strictCov_spec (X := X) ht (one_lt_aleph0.trans hu)
  have hb : StrictCoverBound X κ θ σ (strictCov X κ θ σ) := hc.1
  split
  · next hy =>
      have hx : (#X).IsSingular := ⟨hk.trans hl.le,(hy.2.trans (ht.trans_lt hl)).ne⟩
      exact le_antisymm
        (hc.2 (h.strict_cover hk ht hl hs hu (Order.lt_succ _).le (fun _ _ => le_rfl)))
        ((ppGammaStrict_lower hx hy.1 hy.2).trans (hb.pp_le hl.le le_rfl))
  next hy =>
    refine le_antisymm (hc.2 (h.strict_cover hk ht hl hs hu le_rfl
      (fun h₁ h₂ => (hy ⟨h₁,h₂⟩).elim))) ?_
    obtain ⟨P,hP,hb',hcov⟩ := hb
    have he : CoverBound X κ 1 σ (strictCov X κ θ σ) :=
      ⟨P,hP,fun C hc => (hb' C hc).le,fun S hs => hcov S (hs.trans_lt hθ)⟩
    exact he.base hk hl le_rfl

theorem cov_size (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) (hθ : 1 ≤ θ) (hl : κ < #X)
    (hs : σ.IsRegular) (hu : ℵ₀ < σ) :
    covSize X κ θ σ =
      if σ ≤ (#X).ord.cof ∧ (#X).ord.cof ≤ θ then Order.succ #X else #X := by
  have hc := covSize_spec (X := X) ht (one_lt_aleph0.trans hu)
  have hb : CoverBound X κ θ σ (covSize X κ θ σ) := hc.1
  split
  · next hy =>
      have hx : (#X).IsSingular := ⟨hk.trans hl.le,(hy.2.trans_lt (ht.trans_lt hl)).ne⟩
      refine le_antisymm (hc.2 (h.cover hk ht hl hs hu
        (Order.lt_succ _).le (fun _ _ => le_rfl))) ?_
      exact hb.rep_le hl le_rfl ((gammaRepresentable_succ_iff hx (ht.trans_lt hl)).mp
        (GammaRepresentable.succ hx hy.1 (Order.lt_succ_iff.mpr hy.2)))
  next hy =>
    exact le_antisymm (hc.2 (h.cover hk ht hl hs hu le_rfl
      (fun h₁ h₂ => (hy ⟨h₁,h₂⟩).elim))) (hb.base hk hl hθ)

end ShelahStrong

theorem shelahStrong_iff_full_spectrum :
    ShelahStrong.{u} ↔ ∀ μ θ σ τ : Cardinal.{u}, μ.IsSingular → θ ≤ μ → ℵ₀ ≤ σ →
      (GammaRepresentable μ θ σ τ ↔
        σ ≤ μ.ord.cof ∧ μ.ord.cof < θ ∧ τ = Order.succ μ) := by
  refine ⟨fun h _ _ _ _ => h.gamma_iff,fun h μ hm => ?_⟩
  rw [← ppGammaStrict_cof hm]
  have hr := (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  exact le_antisymm
    (csSup_le' fun τ hτ => ((h μ _ _ τ hm
      (Order.succ_le_iff.mpr hm.cof_ord_lt) le_rfl).mp hτ).2.2.le)
    (ppGammaStrict_lower hm hr (Order.lt_succ _))

end InfinitaryCombinatorics.PCF
