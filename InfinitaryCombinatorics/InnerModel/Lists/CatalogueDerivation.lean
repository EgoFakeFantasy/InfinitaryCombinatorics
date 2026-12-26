import InfinitaryCombinatorics.InnerModel.Lists.CatalogueCuts
import InfinitaryCombinatorics.InnerModel.Lists.ActiveDerivation
import InfinitaryCombinatorics.InnerModel.Lists.Consistency

/-! # Consequences of a counterexample at a singular predecessor

The bounded-predicate dichotomy and the stationary obstruction have
the same language and proof system. Discharge the former in ZFC.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

theoremₛ catalogueFailure_derives : Derives noMeasurableTheory catalogueFailure := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l h catalogueFailure_of_weak_derives))
      (FirstOrderSemantics.sound_l C weakDichotomy_derives)

end InfinitaryCombinatorics.DoddJensen.Guessing
