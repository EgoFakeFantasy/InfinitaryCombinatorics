import InfinitaryCombinatorics.InnerModel.Lists.PredicateApproach
import InfinitaryCombinatorics.InnerModel.Lists.WeakDichotomy

/-! # Guessing or limit cardinality in every bounded predicate universe -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

theoremₛ weakDichotomy_derives : Derives ZFC weakDichotomy := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (weakDichotomy_iff (ZFC.models_zf_l C)).mpr (weak_dichotomy C (predicate_levels C))

theoremₛ meetingDichotomy_derives : Derives ZFC meetingDichotomy := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (meetingDichotomy_iff (ZFC.models_zf_l C)).mpr
    (meeting_dichotomy C (weak_dichotomy C (predicate_levels C)))

end InfinitaryCombinatorics.DoddJensen.Guessing
