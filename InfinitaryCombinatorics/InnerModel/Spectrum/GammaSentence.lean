import InfinitaryCombinatorics.InnerModel.Spectrum.GammaValues

/-! # The four-parameter pseudopower sentence -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate GammaLaw / gammaLaw_m () in M using I :=
  ⟪∀ w μ δ t θ σ τ, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(μ) → Formula.satisfies_isCofinality_iff(δ,μ) →
    δ ∈ μ → hartogs_sat_l(t,μ) → Formula.satisfies_isCardinal_iff(θ) → θ ⊆ μ →
    Formula.satisfies_isCardinal_iff(σ) →
    (Gamma(w,μ,θ,σ,τ) ↔ σ ⊆ δ ∧ δ ∈ θ ∧ Formula.satisfies_extensionalEq_iff_eq(τ,t))⟫

def gammaSpectrum : Sentence := ⟨gammaLaw_m, gammaLaw_m_freeClosed⟩

theoremₛ gamma_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence gammaSpectrum ↔ GammaLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed gammaSpectrum f).symm.trans
    (gammaLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ tails_gamma_derives : Derives ZFC (implication tails gammaSpectrum) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, tails_iff_models Z, gamma_iff_models Z]
  intro law w μ δ t θ σ τ hw cm cf dm next ct le cs
  exact gamma_iff C law hw cm cf dm next ct le cs

theoremₛ gamma_derives : Derives noMeasurableTheory gammaSpectrum := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C tails_gamma_derives)
    (FirstOrderSemantics.sound_l h tails_derives)

theoremₛ gamma_failure_derives :
    Derives ZFC (implication (negated gammaSpectrum) innerMeasurable) := lowerBound gamma_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
