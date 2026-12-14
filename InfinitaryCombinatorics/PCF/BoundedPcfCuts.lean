import InfinitaryCombinatorics.PCF.GammaFiniteRange
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# A local test for bounding spectra by pseudopowers

Two separate arguments for the cut estimate of Sh:805, Theorem 2.6.
First, bounds for ordinary pp at smaller bases already suffice for
Γ-closure with countable cutoff on ideal completeness. Second, one can
work just on the actual family of factors: if its bounded subproducts
stay strictly below μ then every possible cofinality is at most pp(μ).
The size of the family may exceed cf μ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ θ σ ξ τ : Cardinal.{u}}

/-- Test closure at a fixed cut using only representations on the
cofinality of the lower base, without assuming eventual closure there. -/
theorem gammaClosedBeyond_iff_minimal (hr : θ.IsRegular) (hs : σ.IsRegular)
    (hl : θ ≤ ξ) (hu : ξ < μ) :
    GammaClosedBeyond μ θ σ ξ ↔
      ∀ η, ξ < η → η < μ → η.IsSingular → σ ≤ η.ord.cof → η.ord.cof < θ →
        ppGammaStrict η (Order.succ η.ord.cof) σ < μ := by
  constructor
  · intro h η he hm hn hσ hθ
    exact (ppGammaStrict_mono _ (Order.succ_le_iff.mpr hθ) le_rfl).trans_lt
      (h.2 η he hm hn hσ hθ)
  intro h
  refine ⟨hu,fun η he hm hn hσ hθ => lt_of_not_ge fun hη => ?_⟩
  have hne : (gammaCrossings μ ξ θ σ).Nonempty :=
    ⟨η,he,hm.le,hn,hσ,hθ,hη⟩
  obtain ⟨ν,hν,hmin⟩ := Cardinal.lt_wf.has_min _ hne
  have least : IsLeast (gammaCrossings μ ξ θ σ) ν :=
    ⟨hν,fun _ hh => le_of_not_gt (hmin _ hh)⟩
  have hle : ν ≤ η := least.2 ⟨he,hm.le,hn,hσ,hθ,hη⟩
  obtain ⟨hx,_,hsing,ho,hc,hcross⟩ := hν
  rw [(pp_of_least_crossing hl hr hs least).1] at hcross
  exact (h ν hx (hle.trans_lt hm) hsing ho hc).not_ge hcross

/-- The ordinary pp criterion. Only cofinalities strictly below the
prescribed width need be tested. -/
theorem gammaClosedBeyond_iff_pp (hr : θ.IsRegular) (hl : θ ≤ ξ) (hu : ξ < μ) :
    GammaClosedBeyond μ θ ℵ₀ ξ ↔
      ∀ η, ξ < η → η < μ → η.IsSingular → η.ord.cof < θ → pseudopower η < μ := by
  rw [gammaClosedBeyond_iff_minimal hr isRegular_aleph0 hl hu]
  constructor
  · intro h η he hm hn hθ
    rw [← ppGammaStrict_cof hn]
    exact h η he hm hn (isRegular_cof (isSuccLimit_ord hn.aleph0_le)).aleph0_le hθ
  intro h η he hm hn _ hθ
  rw [ppGammaStrict_cof hn]
  exact h η he hm hn hθ

/-- Closure under the spectra of bounded subproducts of *this*
product; not a quantifier over all small sets below μ. -/
def BoundedPcfCuts (a : I → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  ∀ γ < μ, ∀ ν, OnSupport a {i | a i ≤ γ} ν → ν < μ

theorem Possible.initial_support (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : Possible a τ) : OnSupport a {i | a i ≤ τ} τ := by
  obtain ⟨S,hS⟩ := progressive_generator hr hp h
  obtain ⟨_,U,hu,ht⟩ := h
  exact ⟨U,hu,fun hh => ultra_generator hr hp hS hu ht
    (U.subset_small hh fun _ hi => hS.le hr hi),ht⟩

/-- The maximal spectral label, if high, is represented on at most
cf μ coordinates. Low labels in the reduced row cannot carry it: their
cofinalities compose back into an original bounded subproduct. -/
theorem BoundedPcfCuts.represent (h : BoundedPcfCuts a μ)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ i, a i < μ) (hg : IsGreatest {ν | Possible a ν} τ) (ht : μ ≤ τ) :
    GammaRepresentable μ (Order.succ μ.ord.cof) ℵ₀ τ := by
  have hcf : μ.ord.cof ≤ #I := by
    by_contra! hlt
    exact ht.not_gt (h _ (iSup_lt_of_lt_cof_ord hlt hb) τ
      ((Possible.initial_support hr hp hg.1).mono fun i _ =>
        le_ciSup (f := a) ⟨μ,forall_mem_range.mpr fun j => (hb j).le⟩ i))
  obtain ⟨R,c,hc,hf,_⟩ := singular_factors hm
  let S (r : R) := {i | a i < c r}
  have hcvr (i : I) : ∃ r, i ∈ S r := by
    obtain ⟨r,h'⟩ := hf.tend _ (hb i)
    exact ⟨r,h' r le_rfl⟩
  have low (r : R) (ν) (hv : CompleteOn a (S r) ℵ₀ ν) : ν < μ :=
    h _ (hf.below r) ν (((completeOn_aleph0_iff hr).mp hv).mono fun j he => (show a j < c r from he).le)
  obtain ⟨Y,d,hy,_,hrep,hw,_⟩ := complete_size_reduction hr hp isRegular_aleph0
    ((completePossible_aleph0_iff hr).mpr hg.1) (fun _ hv => hg.2 hv) S hcvr
    (fun r hv => ht.not_gt (low r τ hv))
  have poss (y : Y) : Possible a (d y) ∧ d y < μ := by
    obtain ⟨r,hyr⟩ := hrep y
    exact ⟨hyr.completePossible.possible hr,low r _ hyr⟩
  have hd (y) := (poss y).1.1
  have hsize := hy.trans_eq hc
  obtain ⟨hτ,U,hu,htcf⟩ := hw.possible hd
  refine GammaRepresentable.of_product hm (Order.succ_le_iff.mpr hm.cof_ord_lt)
    (Order.lt_succ_iff.mpr hsize) hd (fun y => (poss y).2)
    hu.isProper (complete_aleph0 U) ?_ hτ htcf
  intro γ hγ
  by_contra hn
  let W := {y | ¬ γ < d y}
  have hW : OnSupport d W τ := ⟨U,hu,hn,htcf⟩
  apply ht.not_gt
  apply h γ hγ τ
  apply (completeOn_aleph0_iff hr).mp
  refine CompleteOn.compose (b := fun y : W => d y.val) hr
    (fun i => ((mk_set_le W).trans (hsize.trans hcf)).trans_lt (hp i)) ?_
    ((completePossible_aleph0_iff (fun y : W => hd y.val)).mpr
      ((possible_restrict_iff hd W).mpr hW))
  intro y
  exact (completeOn_aleph0_iff hr).mpr ((Possible.initial_support hr hp (poss y.val).1).mono
    fun _ hi => LE.le.trans hi (le_of_not_gt y.property))

theorem BoundedPcfCuts.le_pp (h : BoundedPcfCuts a μ)
    (hm : μ.IsSingular) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ i, a i < μ) (ht : Possible a τ) : τ ≤ pseudopower μ := by
  obtain ⟨i,_⟩ := ht.lower hr
  obtain ⟨ν,hν,hle,_⟩ := support_maximum hr hp ⟨i,mem_univ i⟩
  have hh (ρ) (hρ : Possible a ρ) : ρ ≤ ν :=
    hle ρ ((hρ.initial_support hr hp).mono (subset_univ _))
  apply (hh τ ht).trans
  rw [← ppGammaStrict_cof hm]
  rcases le_or_gt μ ν with hn | hn
  · exact (h.represent hm hr hp hb ⟨((completeOn_aleph0_iff hr).mpr hν).completePossible.possible hr,
      fun _ hv => hh _ hv⟩ hn).le_pp
  exact hn.le.trans ((Order.le_succ _).trans (ppGammaStrict_lower hm
    (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le (Order.lt_succ _)))

end InfinitaryCombinatorics.PCF
