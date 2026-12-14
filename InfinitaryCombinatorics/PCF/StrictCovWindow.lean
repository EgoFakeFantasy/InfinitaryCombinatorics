import InfinitaryCombinatorics.PCF.GammaCovProduct
import InfinitaryCombinatorics.PCF.GammaSupportSpectrum
import InfinitaryCombinatorics.PCF.StrictCovPP

/-!
# Four-way covering at a strict support cutoff

An application of Eisworth, *Covering numbers and pcf theory*, Theorem 1.
The number θ of allowed coordinates is now a **strict** cutoff:
σ < θ ≤ κ⁺. In particular θ can be singular. Keep the same interval
of regular cardinals throughout, even when its top is κ⁺.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {κ θ σ ρ M : Cardinal.{u}} {a : I → Cardinal.{u}}

private theorem cover_base (hs : 1 < σ) (hu : ℵ₀ ≤ σ) (hk : σ ≤ κ)
    (hl : κ < #X) : #X ≤ covSize X κ σ σ := by
  have h : CoverBound X κ σ σ (covSize X κ σ σ) := (covSize_spec hk hs).1
  exact h.base (hu.trans hk) hl hs.le

/-- It suffices to test inclusive supports between σ and θ. -/
theorem strictCov_le_iff_cuts (hs : 1 < σ) (hu : ℵ₀ ≤ σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    strictCov X (Order.succ κ) θ σ ≤ M ↔
      ∀ ρ, σ ≤ ρ → ρ < θ → covSize X κ ρ σ ≤ M := by
  have hk := Order.lt_succ_iff.mp (hst.trans_le ht)
  have hc := strictCov_spec (X := X) ht hs
  constructor
  · intro h ρ _ hρ
    obtain ⟨P,hP,hc,hf⟩ := hc.1
    exact (covSize_spec (Order.lt_succ_iff.mp (hρ.trans_le ht)) hs).2
      ⟨P,hP.trans h,fun C hC => Order.lt_succ_iff.mp (hc C hC),
        fun S hS => hf S (hS.trans_lt hρ)⟩
  intro h
  have hm := (cover_base hs hu hk hl).trans (h σ le_rfl hst)
  apply hc.2
  refine strictCoverBound_of_smaller (hu.trans (hk.trans (hl.le.trans hm)))
    (ht.trans ((Order.succ_le_iff.mpr hl).trans hm)) ?_
  intro ρ hρ
  have hh := max_lt hst hρ
  obtain ⟨P,hP,hc,hf⟩ := (covSize_spec (X := X)
    (Order.lt_succ_iff.mp (hh.trans_le ht)) hs).1
  exact ⟨P,hP.trans (h _ (le_max_left _ _) hh),hc,
    fun S hS => hf S (hS.trans (le_max_right _ _))⟩

/-- Full-product cofinality, with no progressivity or regularity of θ. -/
theorem strictCov_eq_cofinality (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, κ < a i) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, ν.IsRegular → κ < ν → ν ≤ #X → ν ∈ range a) :
    strictCov X (Order.succ κ) θ σ = gammaCofinalityStrict a θ σ := by
  have h1 := one_lt_aleph0.trans hu
  have eq (ρ) (hσ : σ ≤ ρ) (hρ : ρ < θ) :=
    covSize_eq_cofinality hs hu hσ (Order.lt_succ_iff.mp (hρ.trans_le ht)) hl hr ha hb hall
  have cut := fun {M} => strictCov_le_iff_cuts (M := M) h1 hu.le hst ht hl
  refine le_antisymm (cut.mpr ?_) ?_
  · intro ρ hσ hρ
    rw [eq ρ hσ hρ]
    obtain ⟨D,hD,hd⟩ := (gammaCofinalityStrict_spec θ hr h1).1
    exact (gammaCofinality_spec ρ hr h1).2 ⟨D,hD,(gammaCofinalStrict_iff hr).mp hd _ hρ⟩
  have hk := Order.lt_succ_iff.mp (hst.trans_le ht)
  have step := cut.mp le_rfl
  have hm := (cover_base h1 hu.le hk hl).trans (step _ le_rfl hst)
  refine (gammaCofinalityStrict_le_iff hr h1 (hu.le.trans (hk.trans (hl.le.trans hm)))
    ((min_le_right _ _).trans (ht.trans ((Order.succ_le_iff.mpr hl).trans hm)))).mpr ?_
  intro ρ hρ
  have hh := max_lt hst hρ
  have upper := step _ (le_max_left _ _) hh
  rw [eq _ (le_max_left _ _) hh] at upper
  obtain ⟨D,hD,hd⟩ := (gammaCofinality_spec (max σ ρ) hr h1).1
  exact (gammaCofinality_spec ρ hr h1).2
    ⟨D,hD.trans upper,fun g S hS => hd g S (hS.trans (le_max_right _ _))⟩

/-- Small subproducts using a single strict support bound. -/
def GammaSpectrumStrict (L κ θ σ : Cardinal.{u}) : Set Cardinal.{u} :=
  {τ | ∃ (I : Type u) (a : I → Cardinal.{u}), #I ≤ κ ∧ Function.Injective a ∧
    (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i ≤ L) ∧ GammaPossibleStrict a θ σ τ}

theorem strictCov_eq_spectrum (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    strictCov X (Order.succ κ) θ σ = sSup (GammaSpectrumStrict #X κ θ σ) := by
  have cut := fun {M} => strictCov_le_iff_cuts (M := M) (one_lt_aleph0.trans hu) hu.le hst ht hl
  have hb : strictCov X (Order.succ κ) θ σ ∈ upperBounds (GammaSpectrumStrict #X κ θ σ) := by
    rintro τ ⟨I,b,hi,hin,hr,ha,hb,S,hS,hc⟩
    have hh := max_lt hst hS
    have hu' := cut.mp le_rfl _ (le_max_left _ _) hh
    rw [covSize_eq_spectrum hs hu (le_max_left _ _)
      (Order.lt_succ_iff.mp (hh.trans_le ht)) hl] at hu'
    have bdd := imageSpectrum_bdd (κ := κ) (σ := σ)
      (Ideal.emptyOnly (Point (max σ #S))) (zero_le.trans_lt hl).ne'
    rw [imageSpectrum_empty,show #(Point (max σ #S)) = max σ #S from mk_ord_toType _] at bdd
    exact (le_csSup bdd ⟨I,b,hi,hin,hr,ha,hb,S,le_max_right _ _,hc⟩).trans hu'
  refine le_antisymm (cut.mpr ?_) (csSup_le' hb)
  intro ρ hσ hρ
  rw [covSize_eq_spectrum hs hu hσ (Order.lt_succ_iff.mp (hρ.trans_le ht)) hl]
  refine csSup_le' ?_
  rintro τ ⟨I,b,hi,hin,hr,ha,hb',S,hS,hc⟩
  exact le_csSup ⟨_,hb⟩ ⟨I,b,hi,hin,hr,ha,hb',S,hS.trans_lt hρ,hc⟩

/-- Pseudopower comparison including both endpoints θ = κ⁺ and |X| = κ⁺. -/
theorem strictCov_eq_pp_window (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    strictCov X (Order.succ κ) θ σ = #X + sSup {M | ∃ ν, κ < ν ∧ ν ≤ #X ∧
      ν.IsSingular ∧ σ ≤ ν.ord.cof ∧ ν.ord.cof < θ ∧ M = ppGammaStrict ν θ σ} := by
  have h1 := one_lt_aleph0.trans hu
  have cut := fun {M} => strictCov_le_iff_cuts (M := M) h1 hu.le hst ht hl
  have hk := Order.lt_succ_iff.mp (hst.trans_le ht)
  have hm := (cover_base h1 hu.le hk hl).trans (cut.mp le_rfl _ le_rfl hst)
  let W := {M | ∃ ν, κ < ν ∧ ν ≤ #X ∧ ν.IsSingular ∧ σ ≤ ν.ord.cof ∧
    ν.ord.cof < θ ∧ M = ppGammaStrict ν θ σ}
  have hc : StrictCoverBound X (Order.succ κ) θ σ (strictCov X (Order.succ κ) θ σ) :=
    (strictCov_spec ht h1).1
  have hb : strictCov X (Order.succ κ) θ σ ∈ upperBounds W := by
    rintro _ ⟨ν,hν,hX,_,_,_,rfl⟩
    exact hc.pp_le (Order.succ_le_iff.mpr hν) hX
  have hX := hu.le.trans (hk.trans hl.le)
  rw [add_eq_max hX]
  refine le_antisymm (cut.mpr ?_) (max_le hm (csSup_le' hb))
  intro ρ hσ hρ
  rw [cov_pp hs hu hσ (Order.lt_succ_iff.mp (hρ.trans_le ht)) hl,add_eq_max hX]
  apply max_le_max_left
  refine csSup_le' ?_
  rintro _ ⟨ν,hν,hL,hn,hlo,hhi,rfl⟩
  have hθ := ht.trans (Order.succ_le_iff.mpr hν)
  have hh := ppGammaStrict_mono ν (Order.succ_le_iff.mpr hρ) (le_refl σ)
  rw [ppGammaStrict_succ hn (hρ.trans_le hθ)] at hh
  exact hh.trans (le_csSup ⟨_,hb⟩ ⟨ν,hν,hL,hn,hlo,hhi.trans_lt hρ,rfl⟩)

theorem strictCov_four (hs : σ.IsRegular) (hu : ℵ₀ < σ) (hst : σ < θ)
    (ht : θ ≤ Order.succ κ) (hl : κ < #X) :
    strictCov X (Order.succ κ) θ σ = sSup (GammaSpectrumStrict #X κ θ σ) ∧
    strictCov X (Order.succ κ) θ σ = #X + sSup {M | ∃ ν, κ < ν ∧ ν ≤ #X ∧
      ν.IsSingular ∧ σ ≤ ν.ord.cof ∧ ν.ord.cof < θ ∧ M = ppGammaStrict ν θ σ} ∧
    strictCov X (Order.succ κ) θ σ = gammaCofinalityStrict (regLabel κ #X) θ σ := by
  have hr := (regLabel_spec κ #X).2
  exact ⟨strictCov_eq_spectrum hs hu hst ht hl,strictCov_eq_pp_window hs hu hst ht hl,
    strictCov_eq_cofinality hs hu hst ht hl (fun i => i.property.2.2) (fun i => i.property.2.1)
      (fun i => Order.lt_succ_iff.mp (initial_small i.val))
      (fun ρ hρ hk hL => (hr ρ).mpr ⟨hρ,hk,hL⟩)⟩

end InfinitaryCombinatorics.PCF
