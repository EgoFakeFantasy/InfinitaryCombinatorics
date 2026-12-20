import InfinitaryCombinatorics.InnerModel.Spectrum.Cardinality

/-! # The PCF conjecture as a closed sentence, and the large-cardinal lower bound -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SizeLaw / sizeLaw_m () in M using I :=
  ⟪∀ w κ X a F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isOrdinal_iff(κ) →
    Labels(w,κ,X,a) → Progressive(X,a) → Space(κ,X,a,F) →
      ∃ P R, (∀ τ, τ ∈ P ↔ On(w,X,F,X,τ)) ∧ Formula.satisfies_isRange_iff(R,a) ∧
        Formula.satisfies_equinumerous_iff(P,R)⟫

def pcfConjecture : Sentence := ⟨sizeLaw_m, sizeLaw_m_freeClosed⟩

theoremₛ size_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence pcfConjecture ↔ SizeLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed pcfConjecture f).symm.trans
    (sizeLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ spectrum_size_derives : Derives ZFC (implication spectra pcfConjecture) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, spectra_iff_models Z, size_iff_models Z]
  intro law w κ X a F hw ord lab prog space
  obtain_dep ⟨P, mem⟩ := collectSpectrum C w space
  obtainₛ R, ran := ⟪ranₛ(a)⟫ via Z, lab.1
  exact ⟨P, R, mem, ran, equalSize C hw ord lab ran
    (fun τ => (mem τ).trans (law w κ X a F τ hw ord lab prog space))⟩

theoremₛ pcf_derives : Derives noMeasurableTheory pcfConjecture := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C spectrum_size_derives)
    (FirstOrderSemantics.sound_l h spectra_derives)

theoremₛ pcf_failure_derives :
    Derives ZFC (implication (negated pcfConjecture) innerMeasurable) :=
  lowerBound pcf_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
