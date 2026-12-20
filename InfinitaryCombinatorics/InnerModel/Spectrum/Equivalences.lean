import InfinitaryCombinatorics.InnerModel.Spectrum.Compressed
import InfinitaryCombinatorics.InnerModel.Spectrum.FromSpectrum
import InfinitaryCombinatorics.InnerModel.Spectrum.Systems

/-! # Pseudopowers, progressive spectra and initial systems in object ZFC

No inner-model hypothesis occurs in these equivalences. In particular
the pseudopower sentence alone supplies the scales needed to classify
every progressive product. No converse from the equality of spectrum
cardinalities is used.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theoremₛ limitsOfPP (law : PpLaw I) : LimitScales I := by
  intro w κ X a F μ θ U D hw ord lab prog space ultra du cut acc sees next
  exact scaleFromPP C law hw ord lab prog space ultra du cut acc sees next

theoremₛ spectrumOfPP (law : PpLaw I) : SpectrumLaw I := by
  intro w κ X a F τ hw ord lab prog space
  exact spectrumWith C (limitsOfPP C law) hw ord lab prog space

theoremₛ generatorsOfPP (law : PpLaw I) : GeneratorLaw I := by
  intro w κ X a F τ B hw ord lab prog space _ reg cut
  have lim : LimitScales I := limitsOfPP C law
  exact ⟨generatesWith C lim hw ord lab prog space reg cut,
    closedNestedWith C lim hw ord lab prog space reg cut⟩

end

theoremₛ pp_spectra_derives : Derives ZFC (implication pseudopowers spectra) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, pp_iff_models Z, spectra_iff_models Z]
  exact spectrumOfPP C

theoremₛ pp_generators_derives : Derives ZFC (implication pseudopowers generators) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, pp_iff_models Z, generators_iff_models Z]
  exact generatorsOfPP C

theoremₛ pp_systems_derives : Derives ZFC (implication pseudopowers systems) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, pp_iff_models Z, systems_iff_models Z]
  exact fun law => systemOfGenerators C (generatorsOfPP C law)

theoremₛ systems_pp_derives : Derives ZFC (implication systems pseudopowers) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, systems_iff_models Z, pp_iff_models Z]
  exact fun law => ppOfBound C (boundOfGenerators C (generatorsOfSystem C law))

end InfinitaryCombinatorics.DoddJensen.Spectrum
