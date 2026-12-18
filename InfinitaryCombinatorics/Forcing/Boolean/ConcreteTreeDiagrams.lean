import InfinitaryCombinatorics.Forcing.Boolean.TreeNullValues

/-! All ten Cichoń values together with the earlier Miller and Laver separations. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable BaireCategory CantorMass

def millerDiagramTheory := YesMetaZFC.SetTheory.Theory.insert millerDiagram millerGroupwiseTheory
def laverDiagramTheory := YesMetaZFC.SetTheory.Theory.insert laverDiagram laverNullTheory

namespace Iteration

def millerHistory := joint (joint millerRows GroupwiseTrees.gTwo) gGap
def nineHistory := joint (joint laverHistory compactOne) dominatingNine

theoremₛ miller_diagram_result :
    Result.{0} Miller.formula (joint (joint millerHistory RandomIteration.small) millerDiagram) true := by
  apply augment (miller_g_result.jointly RandomIteration.miller_small)
  intro M z η h
  obtain ⟨old,small⟩ := (joint_iff η millerHistory RandomIteration.small).mp h
  have group := ((joint_iff η _ gGap).mp old).1
  have rows := ((joint_iff η millerRows GroupwiseTrees.gTwo).mp group).1
  obtain ⟨prior,four⟩ := (joint_iff η _ millerFour).mp rows
  exact miller_diagram z η ((joint_iff η millerDense nonOne).mp prior).1 four small

theoremₛ laver_diagram_result :
    Result.{0} Laver.formula (joint (joint nineHistory RandomIteration.small) laverDiagram) true := by
  apply augment (laver_null_result.jointly RandomIteration.laver_small)
  intro M z η h
  obtain ⟨old,small⟩ := (joint_iff η nineHistory RandomIteration.small).mp h
  exact laver_diagram z η ((joint_iff η _ dominatingNine).mp old).2 small

/-- Reuse the earlier terminal histories on the same row. In
particular no second generic is used to get the positive set. -/
theoremₛ miller_diagram_terminal :
    Result.{1} Miller.formula (joint millerGroupwisePackage millerDiagram) true := by
  apply miller_g_terminal.jointly
  apply (miller_g_terminal.jointly RandomIteration.miller_small).map
  intro M z η h
  obtain ⟨old,small⟩ := (joint_iff η millerGroupwisePackage RandomIteration.small).mp h
  obtain ⟨prior,four⟩ := (joint_iff η millerJoint millerFour).mp ((joint_iff η _ gGap).mp old).1
  exact miller_diagram z η (miller_dense z η (miller_read z η prior).1) four small

theoremₛ laver_diagram_terminal :
    Result.{1} Laver.formula (joint laverNullPackage laverDiagram) true := by
  apply laver_null_terminal.jointly
  apply (laver_null_terminal.jointly RandomIteration.laver_small).map
  intro M z η h
  obtain ⟨old,small⟩ := (joint_iff η laverNullPackage RandomIteration.small).mp h
  exact laver_diagram z η ((joint_iff η _ dominatingNine).mp old).2 small

end Iteration

def buildMillerDiagram := properResult Miller.formula
  (joint (joint Iteration.millerHistory RandomIteration.small) millerDiagram)

theoremₛ derives_buildMillerDiagram : Derives ZFC buildMillerDiagram :=
  derives_proper_result _ _ Miller.presentation.projections Iteration.miller_diagram_result

theoremₛ miller_diagram_model : ∃ M : Structure.{1}, M.Models millerDiagramTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.miller_diagram_terminal.model (long_model _ true Miller.ordered)
  exact ⟨M,Iteration.read_joint h Iteration.miller_g_prior⟩

theorem miller_diagram_concrete : Consistent millerDiagramTheory := by
  obtain ⟨_,h⟩ := miller_diagram_model
  exact FirstOrderSemantics.consistent_l h

def buildLaverDiagram := properResult Laver.formula
  (joint (joint Iteration.nineHistory RandomIteration.small) laverDiagram)

theoremₛ derives_buildLaverDiagram : Derives ZFC buildLaverDiagram :=
  derives_proper_result _ _ Laver.presentation.projections Iteration.laver_diagram_result

theoremₛ laver_diagram_model : ∃ M : Structure.{1}, M.Models laverDiagramTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.laver_diagram_terminal.model (long_model _ true Laver.ordered)
  exact ⟨M,Iteration.read_joint h Iteration.laver_null_prior⟩

theorem laver_diagram_concrete : Consistent laverDiagramTheory := by
  obtain ⟨_,h⟩ := laver_diagram_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
