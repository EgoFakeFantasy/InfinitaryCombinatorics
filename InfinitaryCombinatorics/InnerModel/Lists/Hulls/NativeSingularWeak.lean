import InfinitaryCombinatorics.InnerModel.Lists.Hulls.SingularWeak
import InfinitaryCombinatorics.InnerModel.Lists.NativeCoreWeak

/-! # Ambient weak square and the lower bound from one failure

The statement and the equivalence with weak square are those of
`NativeCoreWeak`. The new derivation has no square premise.
复用既有弱平方闭句及其双向读回，不再以核心模型中的平方为前提。 -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
open YesMetaZFC.SetTheory.Ideal
universe u

theorem singular_weak_squares_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) :
    SingularWeakSquares.{u} :=
  singularWeakSquares_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) singularWeakSquares_derives)

theorem inner_measurable_of_singular_weak_square_failure {χ : Cardinal.{u}}
    (sing : χ.IsSingular) (fail : ¬ WeakSquare χ) : HasInnerMeasurable.{u} :=
  Classical.byContradiction fun no => fail (singular_weak_squares_of_no_inner_measurable no χ sing)

end InfinitaryCombinatorics.DoddJensen.Guessing
