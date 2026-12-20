import InfinitaryCombinatorics.InnerModel.Spectrum.CompleteValues

/-! # Closed sentence for complete spectra -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CompleteLaw / completeLaw_m () in M using I :=
  ⟪∀ w κ X a F σ τ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(κ) →
    Labels(w,κ,X,a) → Progressive(X,a) → Space(κ,X,a,F) →
    Formula.satisfies_isCardinal_iff(σ) → (WithMeets(w,X,F,σ,τ) ↔ Eligible(a,σ,τ))⟫

def completeSpectra : Sentence := ⟨completeLaw_m, completeLaw_m_freeClosed⟩

theoremₛ complete_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence completeSpectra ↔ CompleteLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed completeSpectra f).symm.trans
    (completeLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ tails_complete_derives : Derives ZFC (implication tails completeSpectra) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, tails_iff_models Z, complete_iff_models Z]
  intro law w κ X a F σ τ hw ord lab prog space cs
  exact ⟨eligibleOfScale C law hw ord lab prog space cs, scaleOfEligible C law hw ord lab prog space⟩

theoremₛ complete_derives : Derives noMeasurableTheory completeSpectra := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C tails_complete_derives)
    (FirstOrderSemantics.sound_l h tails_derives)

theoremₛ complete_failure_derives :
    Derives ZFC (implication (negated completeSpectra) innerMeasurable) :=
  lowerBound complete_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
