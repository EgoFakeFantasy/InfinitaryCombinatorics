import InfinitaryCombinatorics.InnerModel.Lists.PredicateConsequences
import InfinitaryCombinatorics.InnerModel.Lists.ActiveFailure

/-! # Failure of local guessing requires active stages -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


theoremₛ activeFailure_derives : Derives noMeasurableTheory activeFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l h activeFailure_of_dichotomy_derives))
      (FirstOrderSemantics.sound_l C meetingDichotomy_derives)


end InfinitaryCombinatorics.DoddJensen.Guessing
