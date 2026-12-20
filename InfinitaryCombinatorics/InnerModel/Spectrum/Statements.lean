import InfinitaryCombinatorics.InnerModel.Spectrum.Generators

/-! # Object sentences for progressive spectra and initial generators -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SpectrumLaw / spectrumLaw_m () in M using I :=
  ⟪∀ w κ X a F τ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(κ) →
    Labels(w,κ,X,a) → Progressive(X,a) → Space(κ,X,a,F) →
    (On(w,X,F,X,τ) ↔ Expected(a,τ))⟫

set_predicate GeneratorLaw / generatorLaw_m () in M using I :=
  ⟪∀ w κ X a F τ B, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(κ) →
    Labels(w,κ,X,a) → Progressive(X,a) → Space(κ,X,a,F) →
    Formula.satisfies_isInfiniteCardinal_iff(w,τ) → Formula.satisfies_isCofinality_iff(τ,τ) →
    AtMost(X,a,τ,B) → Generates(w,X,F,τ,B) ∧ Closed(w,X,a,F,B) ∧ Nested(w,X,a,F,B)⟫

end

def spectra : Sentence := ⟨spectrumLaw_m, spectrumLaw_m_freeClosed⟩
def generators : Sentence := ⟨generatorLaw_m, generatorLaw_m_freeClosed⟩

theoremₛ spectra_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence spectra ↔ SpectrumLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed spectra f).symm.trans
    (spectrumLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ generators_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence generators ↔ GeneratorLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed generators f).symm.trans
    (generatorLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ tails_spectra_derives : Derives ZFC (implication tails spectra) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, tails_iff_models Z, spectra_iff_models Z]
  intro law w κ X a F τ hw ord lab prog space
  exact spectrum C law hw ord lab prog space

theoremₛ tails_generators_derives : Derives ZFC (implication tails generators) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, tails_iff_models Z, generators_iff_models Z]
  intro law w κ X a F τ B hw ord lab prog space _ reg cut
  exact ⟨generates C law hw ord lab prog space reg cut,
    closedNested C law hw ord lab prog space reg cut⟩

theoremₛ spectra_derives : Derives noMeasurableTheory spectra := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C tails_spectra_derives)
    (FirstOrderSemantics.sound_l h tails_derives)

theoremₛ generators_derives : Derives noMeasurableTheory generators := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C tails_generators_derives)
    (FirstOrderSemantics.sound_l h tails_derives)

theoremₛ spectrum_failure_derives :
    Derives ZFC (implication (negated spectra) innerMeasurable) := lowerBound spectra_derives

theoremₛ generators_failure_derives :
    Derives ZFC (implication (negated generators) innerMeasurable) := lowerBound generators_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
