import InfinitaryCombinatorics.Forcing.Boolean.DominatingNull

/-! Compact covers in the Laver and Mathias models and all ten Mathias values. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open Definable BaireCategory CantorMass

def laverNullTheory := YesMetaZFC.SetTheory.Theory.insert dominatingNine
  (YesMetaZFC.SetTheory.Theory.insert compactOne laverGroupwiseTheory)

def mathiasDiagramTheory := YesMetaZFC.SetTheory.Theory.insert highUniformity
  (YesMetaZFC.SetTheory.Theory.insert compactOne mathiasGroupwiseTheory)

namespace Iteration
universe u

theoremₛ laver_compact : Result.{u} Laver.formula compactOne true :=
  CantorMass.small_cover _ Laver.presentation.projections Laver.derives_laver_iteration

theoremₛ mathias_compact : Result.{u} Mathias.formula compactOne true :=
  CantorMass.small_cover _ Mathias.presentation.projections Mathias.derives_laver_iteration

def laverHistory := joint (joint laverRows GroupwiseTrees.gTwo) gGap
def mathiasHistory := joint (joint mathiasPH phGap) hgLarge

/-- Retain the compact cover as a sentence in addition to the values
computed from it. All conjuncts hold for the very same generic. -/
theoremₛ laver_null_result :
    Result.{0} Laver.formula (joint (joint laverHistory compactOne) dominatingNine) true := by
  apply augment (laver_g_result.jointly laver_compact)
  intro M z η sat
  obtain ⟨hist,cov⟩ := (joint_iff η laverHistory compactOne).mp sat
  have g := ((joint_iff η _ gGap).mp hist).1
  have rows := ((joint_iff η laverRows GroupwiseTrees.gTwo).mp g).1
  have p := ((joint_iff η _ smallSplit).mp rows).1
  have four := ((joint_iff η _ pOne).mp p).1
  obtain ⟨large,category⟩ := (joint_iff η _ dominatingFour).mp four
  exact dominating_nine z η ((joint_iff η largeTwo dominatingFour).mpr
    ⟨((joint_iff η largeTwo covOne).mp large).1,category⟩) cov

theoremₛ mathias_diagram_result :
    Result.{0} Mathias.formula (joint (joint mathiasHistory compactOne) highUniformity) true := by
  have group := augment (τ := hgLarge) mathias_dense_result fun z η h =>
    high_groupwise z η ((joint_iff η _ phGap).mp h).2
  apply augment (group.jointly mathias_compact)
  intro M z η sat
  obtain ⟨hist,cov⟩ := (joint_iff η mathiasHistory compactOne).mp sat
  have gap := ((joint_iff η _ hgLarge).mp hist).1
  have ph := ((joint_iff η mathiasPH phGap).mp gap).1
  have p := ((joint_iff η _ Mathias.hTwo).mp ph).1
  have four := ((joint_iff η _ pOne).mp p).1
  obtain ⟨old,large⟩ := (joint_iff η _ (joint largeTwo dominatingFour)).mp four
  exact mathias_diagram z η ((joint_iff η mathiasMad covOne).mp old).1
    (dominating_nine z η large cov)

def laverNullPackage := joint (joint laverGroupwisePackage compactOne) dominatingNine
def mathiasGroupwisePackage := joint mathiasDensePackage hgLarge
def mathiasDiagramPackage := joint (joint mathiasGroupwisePackage compactOne) highUniformity

theoremₛ laver_null_terminal : Result.{1} Laver.formula laverNullPackage true := by
  have old := laver_g_terminal.jointly laver_compact
  apply old.jointly
  apply old.map
  intro M z η sat
  obtain ⟨g,cov⟩ := (joint_iff η laverGroupwisePackage compactOne).mp sat
  have split := ((joint_iff η _ gGap).mp g).1
  exact dominating_nine z η ((joint_iff η _ smallSplit).mp split).1 cov

theoremₛ mathias_diagram_terminal : Result.{1} Mathias.formula mathiasDiagramPackage true := by
  have group := mathias_dense_terminal.jointly (mathias_dense_terminal.map
    (σ := hgLarge) fun z η h =>
      high_groupwise z η ((joint_iff η _ phGap).mp h).2)
  have old := group.jointly mathias_compact
  apply old.jointly
  apply old.map
  intro M z η sat
  obtain ⟨g,cov⟩ := (joint_iff η mathiasGroupwisePackage compactOne).mp sat
  have dense := ((joint_iff η _ hgLarge).mp g).1
  have high := ((joint_iff η _ phGap).mp dense).1
  have both := ((joint_iff η _ Mathias.hTwo).mp high).1
  obtain ⟨old,large⟩ := (joint_iff η mathiasMad (joint largeTwo dominatingFour)).mp both
  exact mathias_diagram z η old (dominating_nine z η large cov)

theoremₛ laver_null_prior {M : Structure.{1}} (h : M.Models (withSentence laverNullPackage)) :
    M.Models laverNullTheory := read_joint h fun a => read_joint a laver_g_prior

theoremₛ mathias_diagram_prior {M : Structure.{1}} (h : M.Models (withSentence mathiasDiagramPackage)) :
    M.Models mathiasDiagramTheory :=
  read_joint h fun a => read_joint a fun b => read_joint b mathias_dense_prior

end Iteration

def buildLaverNull := properResult Laver.formula
  (joint (joint Iteration.laverHistory compactOne) dominatingNine)
def buildMathiasDiagram := properResult Mathias.formula
  (joint (joint Iteration.mathiasHistory compactOne) highUniformity)

theoremₛ derives_buildLaverNull : Derives ZFC buildLaverNull :=
  derives_proper_result _ _ Laver.presentation.projections Iteration.laver_null_result

theoremₛ derives_buildMathiasDiagram : Derives ZFC buildMathiasDiagram :=
  derives_proper_result _ _ Mathias.presentation.projections Iteration.mathias_diagram_result

theoremₛ laver_null_model : ∃ M : Structure.{1}, M.Models laverNullTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.laver_null_terminal.model (long_model _ true Laver.ordered)
  exact ⟨M,Iteration.laver_null_prior h⟩

theoremₛ mathias_diagram_model : ∃ M : Structure.{1}, M.Models mathiasDiagramTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.mathias_diagram_terminal.model (long_model _ true Mathias.ordered)
  exact ⟨M,Iteration.mathias_diagram_prior h⟩

theorem laver_null_concrete : Consistent laverNullTheory := by
  obtain ⟨_,h⟩ := laver_null_model
  exact FirstOrderSemantics.consistent_l h

theorem mathias_diagram_concrete : Consistent mathiasDiagramTheory := by
  obtain ⟨_,h⟩ := mathias_diagram_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
