import InfinitaryCombinatorics.Forcing.Boolean.PerfectCategory

/-! Simultaneous small localization, difference, category and splitting with large continuum. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable

def perfectFourTheory := YesMetaZFC.SetTheory.Theory.insert perfectFour perfectLowerTheory

def perfectPackage := joint (joint BinaryTree.terminal Narrow.traceOne) (joint perfectDense perfectFour)

namespace Iteration

theoremₛ perfect_four_result (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    Result.{0} (TreeFactor.formula L) perfectPackage true := by
  have pr := (BinaryTree.presentation L top spec).projections
  apply augment ((perfect_result L top spec bound).jointly (Narrow.old_slaloms _ pr keep))
  intro M z η h
  have old := ((joint_iff η BinaryTree.terminal Narrow.traceOne).mp h).1
  exact (joint_iff η perfectDense perfectFour).mpr
    ⟨perfect_dense z η (perfect_read z η old).1,perfect_four z η h⟩

theoremₛ derives_perfect_four (L : BinarySchema 1) (top : TreeFactor.Full.{0} L)
    (spec : BinaryTree.Presents.{0} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    Derives ZFC (properResult (TreeFactor.formula L) perfectPackage) :=
  derives_proper_result _ _ (BinaryTree.presentation L top spec).projections
    (perfect_four_result L top spec bound keep)

theoremₛ perfect_prior {M : Structure.{1}} (h : M.Models (withSentence BinaryTree.terminal)) :
    M.Models perfectLowerTheory := by
  have old : M.Models perfectDenseTheory := strengthen (extend h perfect_read) perfect_dense
  exact add_sentence (σ := perfectDense) old (fun _ hs => .inr (.inr (.inr (.inl hs))))
    (.inl rfl) perfect_lower

theoremₛ perfect_four_model (L : BinarySchema 1) (top : TreeFactor.Full.{1} L)
    (spec : BinaryTree.Presents.{1} L)
    (bound : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    (keep : Derives ZFC (Narrow.sacks (TreeFactor.formula L))) :
    ∃ M : Structure.{1}, M.Models perfectFourTheory := by
  have pr := (BinaryTree.presentation L top spec).projections
  have old := perfect_result L top spec bound
  exact extend_result old ((old.jointly (Narrow.old_slaloms _ pr keep)).map perfect_four)
    perfect_prior pr.toOrdered

end Iteration

def buildSacksFour := properResult CountableSupport.Sacks.formula perfectPackage

theorem derives_buildSacksFour : Derives ZFC buildSacksFour :=
  Iteration.derives_perfect_four _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration CountableSupport.Sacks.derives_sacks_iteration

theorem sacks_four_model : ∃ M : Structure.{1}, M.Models perfectFourTheory :=
  Iteration.perfect_four_model _ CountableSupport.Sacks.full CountableSupport.Sacks.presents
    CountableSupport.Sacks.derives_bounding_iteration CountableSupport.Sacks.derives_sacks_iteration

theorem sacks_four_concrete : Consistent perfectFourTheory := by
  obtain ⟨_,h⟩ := sacks_four_model
  exact FirstOrderSemantics.consistent_l h

def buildSilverFour := properResult CountableSupport.Silver.formula perfectPackage

theorem derives_buildSilverFour : Derives ZFC buildSilverFour :=
  Iteration.derives_perfect_four _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration CountableSupport.Silver.derives_sacks_iteration

theorem silver_four_model : ∃ M : Structure.{1}, M.Models perfectFourTheory :=
  Iteration.perfect_four_model _ CountableSupport.Silver.full CountableSupport.Silver.presents
    CountableSupport.Silver.derives_bounding_iteration CountableSupport.Silver.derives_sacks_iteration

theorem silver_four_concrete : Consistent perfectFourTheory := by
  obtain ⟨_,h⟩ := silver_four_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
