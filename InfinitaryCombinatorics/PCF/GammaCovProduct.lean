import InfinitaryCombinatorics.PCF.GammaIdealImages
import InfinitaryCombinatorics.PCF.CovPP
import InfinitaryCombinatorics.PCF.LocalHullComparison

/-!
# The four cardinals in the cov vs. pp theorem

Eisworth, *Covering numbers and pcf theory*, Theorem 1. Use Theorem 3
with the least ideal to obtain the small-product and full-product terms.
The ordinary pseudopower term is the original `cov_pp` theorem; in
particular its definition is not changed to an image pseudopower.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {κ θ σ M L : Cardinal.{u}}

/-- Cover every list modulo the least ideal iff every subset of
size ≤ |Y| can be covered. No inhabitance assumption on X or Y. -/
theorem imageCoverBound_empty_iff (hs : 0 < σ) :
    ImageCoverBound (Ideal.emptyOnly Y) X κ σ M ↔ CoverBound X κ #Y σ M := by
  classical
  constructor
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨P,hp,hc,fun S hS => ?_⟩
    by_cases hn : S.Nonempty
    · obtain ⟨e⟩ : Nonempty (S ↪ Y) := hS
      let p := Function.extend e (Subtype.val : S → X) (fun _ => hn.choose)
      obtain ⟨F,hF,hf,he⟩ := h p
      refine ⟨F,hF,hf,fun x hx => ?_⟩
      have hh : p (e ⟨x,hx⟩) ∈ ⋃₀ F := not_not.mp (he _)
      simpa only [p,e.injective.extend_apply] using hh
    · exact ⟨∅,empty_subset _,by simpa using hs,fun i hi => (hn ⟨i,hi⟩).elim⟩
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨P,hp,hc,fun g => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := h (range g) mk_range_le
    exact ⟨F,hF,hf,(Ideal.emptyOnly Y).eventually_of_forall fun y => he (mem_range_self y)⟩

theorem imageCov_empty (Y X : Type u) (κ : Cardinal.{u}) (hs : 0 < σ) :
    imageCov (Ideal.emptyOnly Y) X κ σ = covSize X κ #Y σ := by
  simp only [imageCov,covSize,imageCoverBound_empty_iff hs]

/-- Union of the Γ(θ⁺, σ)-spectra of all sets of ≤ κ many regular
cardinals in (κ,L]. The outer products have distinct labels. -/
def GammaSpectrum (L κ θ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {τ | ∃ (I : Type u) (a : I → Cardinal.{u}), #I ≤ κ ∧ Function.Injective a ∧
    (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i ≤ L) ∧ GammaPossible a θ σ τ}

theorem imageSpectrum_empty (Y : Type u) (L κ σ : Cardinal.{u}) :
    ImageSpectrum (Ideal.emptyOnly Y) L κ σ = GammaSpectrum L κ #Y σ := by
  ext τ
  constructor
  · rintro ⟨I,a,hi,hin,hr,ha,hb,h⟩
    exact ⟨I,a,hi,hin,hr,ha,hb,(imagePossible_empty_iff hr).mp h⟩
  · rintro ⟨I,a,hi,hin,hr,ha,hb,h⟩
    exact ⟨I,a,hi,hin,hr,ha,hb,(imagePossible_empty_iff hr).mpr h⟩

private theorem proper_point (ht : 0 < θ) : (Ideal.emptyOnly (Point θ)).IsProper := by
  have hn : Nonempty (Point θ) := mk_ne_zero_iff.mp (by
    simpa only [Point,mk_ord_toType] using ht.ne')
  exact fun h => h hn.some trivial

/-- Theorem 1 (1) = (2) without choosing a presentation of the full interval. -/
theorem covSize_eq_spectrum (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) :
    covSize X κ θ σ = sSup (GammaSpectrum #X κ θ σ) := by
  have he : #(Point θ) = θ := mk_ord_toType _
  simpa only [imageCov_empty _ _ _ hs.pos,imageSpectrum_empty,he] using
    imageCov_eq_spectrum (proper_point (hs.pos.trans_le hst)) (complete_emptyOnly _ σ)
      hs hu (hst.trans_eq he.symm) (he.trans_le ht) hl

/-- Theorem 1 (1) = (4); the whole interval need not be progressive. -/
theorem covSize_eq_cofinality (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ #X → ρ ∈ range a) :
    covSize X κ θ σ = gammaCofinality a θ σ := by
  have he : #(Point θ) = θ := mk_ord_toType _
  simpa only [imageCov_empty _ _ _ hs.pos,imageCofinality_empty _ hr hs.pos,he] using
    imageCov_eq_cofinality (proper_point (hs.pos.trans_le hst)) (complete_emptyOnly _ σ)
      hs hu (hst.trans_eq he.symm) (he.trans_le ht) hl hr ha hb hall

/-- Theorem 1 with all four expressions in the same universe.
The enumeration of R(κ, |X|] is allowed to have repetitions. -/
theorem cov_pp_four (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ρ, ρ.IsRegular → κ < ρ → ρ ≤ #X → ρ ∈ range a) :
    covSize X κ θ σ = sSup (GammaSpectrum #X κ θ σ) ∧
    covSize X κ θ σ = #X + sSup (GammaValues #X κ θ σ) ∧
    covSize X κ θ σ = gammaCofinality a θ σ :=
  ⟨covSize_eq_spectrum hs hu hst ht hl,cov_pp hs hu hst ht hl,
    covSize_eq_cofinality hs hu hst ht hl hr ha hb hall⟩

/-- One canonical index per regular cardinal in (κ,L], without
raising the universe by using a subtype of Cardinal itself. -/
def RegWindow (κ L : Cardinal.{u}) :=
  {x : Point (Order.succ L) // cofAnchor x = x ∧ κ < #(Iio x) ∧ (#(Iio x)).IsRegular}

noncomputable def regLabel (κ L : Cardinal.{u}) (i : RegWindow κ L) : Cardinal.{u} :=
  #(Iio i.val)

theorem regLabel_spec (κ L : Cardinal.{u}) :
    Function.Injective (regLabel κ L) ∧
      ∀ ρ, ρ ∈ range (regLabel κ L) ↔ ρ.IsRegular ∧ κ < ρ ∧ ρ ≤ L := by
  constructor
  · intro x y h
    exact Subtype.ext ((cofAnchor_key x.property.2.2 (initial_small x.val)).unique
      ⟨x.property.1,rfl⟩ ⟨y.property.1,h.symm⟩)
  · intro ρ
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.property.2.2,i.property.2.1,Order.lt_succ_iff.mp (initial_small i.val)⟩
    · rintro ⟨hr,hk,hl⟩
      obtain ⟨x,⟨hx,he⟩,_⟩ := cofAnchor_key hr (Order.lt_succ_of_le hl)
      exact ⟨⟨x,hx,hk.trans_eq he.symm,he.symm ▸ hr⟩,he⟩

/-- The four-way equality without any enumeration parameter. -/
theorem cov_pp_window (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ ≤ θ)
    (ht : θ ≤ κ) (hl : κ < #X) :
    covSize X κ θ σ = sSup (GammaSpectrum #X κ θ σ) ∧
    covSize X κ θ σ = #X + sSup (GammaValues #X κ θ σ) ∧
    covSize X κ θ σ = gammaCofinality (regLabel κ #X) θ σ := by
  have hr := (regLabel_spec κ #X).2
  exact cov_pp_four hs hu hst ht hl (fun i => i.property.2.2) (fun i => i.property.2.1)
    (fun i => Order.lt_succ_iff.mp (initial_small i.val))
    (fun ρ hρ hk hL => (hr ρ).mpr ⟨hρ,hk,hL⟩)

end InfinitaryCombinatorics.PCF
