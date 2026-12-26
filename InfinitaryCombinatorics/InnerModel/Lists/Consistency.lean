import InfinitaryCombinatorics.InnerModel.Lists.PredicateObstruction
import InfinitaryCombinatorics.InnerModel.Lists.RelativeStrength

/-! # Lower bound for the consistency of each form of failure -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


/-- In a single witness model, the same successor is inaccessible
in each bounded-predicate universe. -/
theoremₛ weak_failure_consistency
    (h : Consistent (SetTheory.Theory.insert failsWeak ZFC)) :
    Consistent (SetTheory.Theory.insert hasInaccessible ZFC) :=
  failure_strength inaccessibleFailure_derives (.inl h)

theoremₛ meeting_failure_consistency
    (h : Consistent (SetTheory.Theory.insert failsWithMeeting ZFC)) :
    Consistent (SetTheory.Theory.insert hasInaccessible ZFC) :=
  failure_strength inaccessibleFailure_derives (.inr h)


end InfinitaryCombinatorics.DoddJensen.Guessing
