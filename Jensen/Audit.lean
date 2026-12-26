import DiamondPlusExistence
import StrongGuessExistence
import MorassTwoLevelPieces
import MorassTwoWidthGap
import MorassTwoFiniteTowers
import MorassTwoContinuous
import MorassTwoLongTowers
import MorassTwoLevelProjection
import MorassTwoPivotLaw
import MorassTwoSpineLaw
import MorassTwoAtlasLaw
import MorassTwoLargeAtlasLaw
import MorassTwoColumnLaw
import MorassTwoCriterion
import MorassTwoExtension
import MorassTwoFinite
import MorassTwoPauses
import MorassTwoAgreement
import MorassTwoAtlas
import MorassTwoInduction
import MorassExistence
import MorassNumberedLine
import MorassNumberedRows
import MorassBoundedLabels
import MorassCrossingEndpoints
import MorassCrossingSupply
import MorassCommonChart
import MorassSpanFactor
import MorassFirstSpan
import MorassLocalEndpoints
import MorassEndpointDichotomy
import MorassGeneratedLocations
import MorassLocationClub
import MorassEndAssembly
import MorassAssembly
import MorassComparisonStep
import MorassContinuousRow
import MorassVirtualLimit
import MorassSplitRow
import MorassCofinalRow
import MorassComparisonTop
import MorassUnmarkedLimit
import MorassLastMark
import MorassSegmentSystem
import MorassCoordinateAgreement
import MorassFactorPrefix
import MorassSelectedAgreement
import MorassBoundedCharts
import MorassCollapseBound
import MorassOrdinalExtension
import MorassTerminalSystem
import MorassClubCharts
import MorassLocalTop
import MorassMarkedLimit
import MorassLowerDiagram
import MorassSuccessorStep
import MorassCofinal
import MorassLongChain
import MorassCompletion
import MorassLimitStep
import MorassCriterion
import SquareInheritance
import SquareConstructible
import BaseBottom
import ScheduleProjection
import MicroCofinality
import FineWitness
import FineCases
import FineRow
import SquareReduction
import SquareCompletion
import Width
import Transitions
import System
import CollapseLevels
import Lean

section
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project InfinitaryCombinatorics.Jensen

example : Derives ZFL Morass.statement := Morass.statement_derives

example : Derives ZF (Thinning.inL Morass.statement) :=
  Morass.statement_in_L_derives

example : Derives ZFL Morass.numberedRows := Morass.numberedRows_derives

example : Derives ZF (Thinning.inL Morass.numberedRows) :=
  Morass.numberedRows_in_L_derives

example : Derives ZFL Morass.boundedLabels := Morass.boundedLabels_derives

example : Derives ZF (Thinning.inL Morass.boundedLabels) :=
  Morass.boundedLabels_in_L_derives

example : Derives ZF Morass.crossingEndpoints := Morass.crossingEndpoints_derives

example : Derives ZF (Thinning.inL Morass.crossingEndpoints) :=
  Morass.crossingEndpoints_in_L_derives

example : Derives ZFL Morass.crossingSupply := Morass.crossingSupply_derives

example : Derives ZF (Thinning.inL Morass.crossingSupply) :=
  Morass.crossingSupply_in_L_derives

example : Derives ZF Morass.commonChart := Morass.commonChart_derives

example : Derives ZF (Thinning.inL Morass.commonChart) :=
  Morass.commonChart_in_L_derives

example : Derives ZF Morass.spanFactor := Morass.spanFactor_derives

example : Derives ZF (Thinning.inL Morass.spanFactor) :=
  Morass.spanFactor_in_L_derives

example : Derives ZFL Morass.spanSupply := Morass.spanSupply_derives

example : Derives ZF (Thinning.inL Morass.spanSupply) :=
  Morass.spanSupply_in_L_derives

example : Derives ZF Morass.continuousSeed := Morass.continuousSeed_derives

example : Derives ZF (Thinning.inL Morass.continuousSeed) :=
  Morass.continuousSeed_in_L_derives

example : Derives ZFL Morass.hereditaryLaw := Morass.hereditaryLaw_derives

example : Derives ZF (Thinning.inL Morass.hereditaryLaw) :=
  Morass.hereditaryLaw_in_L_derives

example : Derives ZFL Morass.smallLimitSupply := Morass.smallLimitSupply_derives

example : Derives ZF (Thinning.inL Morass.smallLimitSupply) :=
  Morass.smallLimitSupply_in_L_derives

example : Derives ZF Morass.localEndpoints := Morass.localEndpoints_derives

example : Derives ZF (Thinning.inL Morass.localEndpoints) :=
  Morass.localEndpoints_in_L_derives

example : Derives ZF Morass.endpointDichotomy := Morass.endpointDichotomy_derives

example : Derives ZF (Thinning.inL Morass.endpointDichotomy) :=
  Morass.endpointDichotomy_in_L_derives

example : Derives ZFL Morass.generatedLocations := Morass.generatedLocations_derives

example : Derives ZF (Thinning.inL Morass.generatedLocations) :=
  Morass.generatedLocations_in_L_derives

example : Derives ZFC Morass.locationClub := Morass.locationClub_derives

example : Derives ZF (Thinning.inL Morass.locationClub) := Morass.locationClub_in_L_derives

example : Derives ZFL Morass.endAssembly := Morass.endAssembly_derives

example : Derives ZF (Thinning.inL Morass.endAssembly) := Morass.endAssembly_in_L_derives

example : Derives ZFC Morass.assembly := Morass.assembly_derives

example : Derives ZF (Thinning.inL Morass.assembly) := Morass.assembly_in_L_derives

example : Derives ZFC Morass.comparisonStep := Morass.comparisonStep_derives

example : Derives ZF (Thinning.inL Morass.comparisonStep) := Morass.comparisonStep_in_L_derives

example : Derives ZFC Morass.continuousRow := Morass.continuousRow_derives

example : Derives ZF (Thinning.inL Morass.continuousRow) := Morass.continuousRow_in_L_derives

example : Derives ZF Morass.virtualLimit := Morass.virtualLimit_derives

example : Derives ZF (Thinning.inL Morass.virtualLimit) := Morass.virtualLimit_in_L_derives

example : Derives ZFC Morass.splitRow := Morass.splitRow_derives

example : Derives ZF (Thinning.inL Morass.splitRow) := Morass.splitRow_in_L_derives

example : Derives ZFC Morass.cofinalRow := Morass.cofinalRow_derives

example : Derives ZF (Thinning.inL Morass.cofinalRow) := Morass.cofinalRow_in_L_derives

example : Derives ZFL Morass.comparisonTop := Morass.comparisonTop_derives

example : Derives ZF (Thinning.inL Morass.comparisonTop) := Morass.comparisonTop_in_L_derives

example : Derives ZFC Morass.straightLimit := Morass.straightLimit_derives

example : Derives ZF (Thinning.inL Morass.straightLimit) := Morass.straightLimit_in_L_derives

example : Derives ZFC Morass.lastMark := Morass.lastMark_derives

example : Derives ZF (Thinning.inL Morass.lastMark) := Morass.lastMark_in_L_derives

example : Derives ZFL Morass.segments := Morass.segments_derives

example : Derives ZF (Thinning.inL Morass.segments) := Morass.segments_in_L_derives

example : Derives ZFL Morass.canonicalCharts := Morass.canonicalCharts_derives

example : Derives ZF (Thinning.inL Morass.canonicalCharts) := Morass.canonicalCharts_in_L_derives

example : Derives ZFL Morass.factorCharts := Morass.factorCharts_derives

example : Derives ZF (Thinning.inL Morass.factorCharts) := Morass.factorCharts_in_L_derives

example : Derives ZFL Morass.prefixCharts := Morass.prefixCharts_derives

example : Derives ZF (Thinning.inL Morass.prefixCharts) := Morass.prefixCharts_in_L_derives

example : Derives ZFL Morass.boundedCharts := Morass.boundedCharts_derives

example : Derives ZF (Thinning.inL Morass.boundedCharts) := Morass.boundedCharts_in_L_derives

example : Derives ZFL Morass.collapseBound := Morass.collapseBound_derives

example : Derives ZF (Thinning.inL Morass.collapseBound) := Morass.collapseBound_in_L_derives

example : Derives ZFL Morass.ordinalRows := Morass.ordinalRows_derives

example : Derives ZF (Thinning.inL Morass.ordinalRows) := Morass.ordinalRows_in_L_derives

example : Derives ZFL Morass.ordinalExtension := Morass.ordinalExtension_derives

example : Derives ZF (Thinning.inL Morass.ordinalExtension) := Morass.ordinalExtension_in_L_derives

example : Derives ZFL Morass.terminalSystem := Morass.terminalSystem_derives

example : Derives ZF (Thinning.inL Morass.terminalSystem) := Morass.terminalSystem_in_L_derives

example : Derives ZFL Morass.clubCharts := Morass.clubCharts_derives

example : Derives ZF (Thinning.inL Morass.clubCharts) := Morass.clubCharts_in_L_derives

example : Derives ZFC Morass.patchTop := Morass.patchTop_derives

example : Derives ZF (Thinning.inL Morass.patchTop) := Morass.patchTop_in_L_derives

example : Derives ZFC Morass.localTop := Morass.localTop_derives

example : Derives ZF (Thinning.inL Morass.localTop) := Morass.localTop_in_L_derives

example : Derives ZFC Morass.markedLimit := Morass.markedLimit_derives

example : Derives ZF (Thinning.inL Morass.markedLimit) := Morass.markedLimit_in_L_derives

example : Derives ZFC Morass.lowerDiagram := Morass.lowerDiagram_derives

example : Derives ZF (Thinning.inL Morass.lowerDiagram) := Morass.lowerDiagram_in_L_derives

example : Derives ZFC Morass.successorStep := Morass.successorStep_derives

example : Derives ZF (Thinning.inL Morass.successorStep) := Morass.successorStep_in_L_derives

example : Derives ZFC Morass.finiteRuns := Morass.finiteRuns_derives

example : Derives ZF (Thinning.inL Morass.finiteRuns) := Morass.finiteRuns_in_L_derives

example : Derives ZFC Morass.cofinalTop := Morass.cofinalTop_derives

example : Derives ZF (Thinning.inL Morass.cofinalTop) := Morass.cofinalTop_in_L_derives

example : Derives ZFC Morass.longChain := Morass.longChain_derives

example : Derives ZF (Thinning.inL Morass.longChain) := Morass.longChain_in_L_derives

example : Derives ZFC Morass.completion := Morass.completion_derives

example : Derives ZF (Thinning.inL Morass.completion) := Morass.completion_in_L_derives

example : Derives ZF Morass.limitStep := Morass.limitStep_derives

example : Derives ZF (Thinning.inL Morass.limitStep) := Morass.limitStep_in_L_derives

example : Derives ZFC Morass.criterion := Morass.criterion_derives

example : Derives ZF (Thinning.inL Morass.criterion) := Morass.criterion_in_L_derives

example : Derives ZF (Thinning.inL Square.ordinalStatement) := Square.ordinal_in_L_derives

example : Derives ZF Square.agreement := Square.agreement_derives

example : Derives ZF Square.outcomeStatement := Square.outcome_derives

example : Derives ZFL Square.statement := Square.square_derives

example : Derives ZF (Thinning.inL Square.statement) := Square.square_in_L_derives

example : Derives ZF (Thinning.inL Square.rankedStatement) := Square.ranked_in_L_derives

example : Derives ZF (Thinning.inL Square.weakStatement) := Square.weak_in_L_derives
end

/-! Retain the original theorem list as public interface checks and audit
the transitive dependencies of all declarations in this project. -/
open Lean Elab Command in
run_elab do
  let roots := #[
    `InfinitaryCombinatorics.Jensen.Diamond.statement_derives,
    `InfinitaryCombinatorics.Jensen.Diamond.statement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.DiamondPlus.statement_derives,
    `InfinitaryCombinatorics.Jensen.DiamondPlus.statement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.DiamondPlus.starStatement_derives,
    `InfinitaryCombinatorics.Jensen.DiamondPlus.starStatement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.requests,
    `InfinitaryCombinatorics.Jensen.MorassTwo.serve,
    `InfinitaryCombinatorics.Jensen.MorassTwo.advance_served,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Protected.build,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Fulfilled.marks,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Fulfilled.pauses,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Seed_d.extend_with_marks,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TraceComparison.club,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TraceComparison.width_gap,
    `InfinitaryCombinatorics.Jensen.MorassTwo.System_d.width_gap,
    `InfinitaryCombinatorics.Jensen.MorassTwo.System_d.no_copies,
    `InfinitaryCombinatorics.Jensen.MorassTwo.widthSeparation_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.widthSeparation_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Diagram_d.light_on,
    `InfinitaryCombinatorics.Jensen.MorassTwo.CutAction_d.product,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.pull,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.enumerate,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.tag_first,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Insertion.copy_inj,
    `InfinitaryCombinatorics.Jensen.MorassTwo.CopyFork.split,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TailPlan.build,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.stage,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.embedding,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TailTable.right,
    `InfinitaryCombinatorics.Jensen.MorassTwo.right_extension,
    `InfinitaryCombinatorics.Jensen.MorassTwo.rightExtension_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.rightExtension_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.upper_successor,
    `InfinitaryCombinatorics.Jensen.MorassTwo.upperSuccessor_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.upperSuccessor_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.stages,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.extend,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.step,
    `InfinitaryCombinatorics.Jensen.MorassTwo.towerStep_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.towerStep_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.start_tower,
    `InfinitaryCombinatorics.Jensen.MorassTwo.finite_towers,
    `InfinitaryCombinatorics.Jensen.MorassTwo.finiteTowers_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.finiteTowers_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Initial.grow,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Initial.inclusions,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Prolong_d.post,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Inclusion_d.prolong,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Prolong_d.vertical,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.inclusion,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Lefts_d.compose,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.spans,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Space.selectEnd,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.later,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.factor,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.joint,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.image_product,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.points,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.arrows,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.transition,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.small_family,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.lights,
    `InfinitaryCombinatorics.Jensen.MorassTwo.lower_union,
    `InfinitaryCombinatorics.Jensen.MorassTwo.DirectUpper.ends,
    `InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.close_at,
    `InfinitaryCombinatorics.Jensen.MorassTwo.OpenTower_d.close,
    `InfinitaryCombinatorics.Jensen.MorassTwo.continuous_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.continuous_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.prefix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Keeps_d.compose,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerStep_d.keeps,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.gather,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.stages,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.spans,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Spans_d.dominates,
    `InfinitaryCombinatorics.Jensen.MorassTwo.CofinalRows_d.small,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.heights,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.full_height,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerUnion.proper_limit,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.complete,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Preferred_d.request,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Preferred_d.cut,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.preferred,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Respects_d.copy,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerChain.advance,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerRun.exists_run,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ProperTables_d.tower,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerAt_d.extend,
    `InfinitaryCombinatorics.Jensen.MorassTwo.long_towers,
    `InfinitaryCombinatorics.Jensen.MorassTwo.all_towers,
    `InfinitaryCombinatorics.Jensen.MorassTwo.longTowers_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.longTowers_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.level_map,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LevelMap_d.unique,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LevelMap_d.product,
    `InfinitaryCombinatorics.Jensen.MorassTwo.project_table,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Projection.triangle,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Projection.directed,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Projection.fork,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Projection.cover,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Projection.diagram,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.project,
    `InfinitaryCombinatorics.Jensen.MorassTwo.projectionLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.projectionLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.long_towers_initial,
    `InfinitaryCombinatorics.Jensen.MorassTwo.projected_towers,
    `InfinitaryCombinatorics.Jensen.MorassTwo.System_d.project,
    `InfinitaryCombinatorics.Jensen.MorassTwo.levelProjection_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.levelProjection_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Lefts_d.old,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.rigid_point,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.rigid_image,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.first,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old_levels,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old_points,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.old,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.post_fixed,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.lift_arrow,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SpanLimit.lefts,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.spans,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Stages_d.old_levels,
    `InfinitaryCombinatorics.Jensen.MorassTwo.spansLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.spansLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.PointStep_d.compose,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Amalgamation_d.point_step,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.fixes_factors,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.point_steps,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.first_move,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.unique_pivot,
    `InfinitaryCombinatorics.Jensen.MorassTwo.pivotLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.pivotLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.at_index,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Tower_d.extend_all,
    `InfinitaryCombinatorics.Jensen.MorassTwo.extendAll_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.extendAll_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitRow.earlier_pair,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.bounds,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.club,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.preimage,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.centre,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Centre_d.centred,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.centre_eq,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.triangle,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.factor_at,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.tail_factors,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.tail_points,
    `InfinitaryCombinatorics.Jensen.MorassTwo.JumpAt_d.discontinuous,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.jump,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.spine,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Spine_d.no_eventually_direct,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TowerExtension_d.eventually_direct,
    `InfinitaryCombinatorics.Jensen.MorassTwo.HighRow.not_direct,
    `InfinitaryCombinatorics.Jensen.MorassTwo.System_d.spine,
    `InfinitaryCombinatorics.Jensen.MorassTwo.spineLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.spineLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Left_d.suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Suffix_d.refine_to,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.reflect_lt,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.pull_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_point,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_arrow,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.carry_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.join_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Amalgamation_d.step_cut,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Skips_d.missed,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Pivot_d.above,
    `InfinitaryCombinatorics.Jensen.MorassTwo.StepCut_d.common,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.hit_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.missed_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.step_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.suffix_step,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.suffixes,
    `InfinitaryCombinatorics.Jensen.MorassTwo.UpperDiagram.common_suffix,
    `InfinitaryCombinatorics.Jensen.MorassTwo.suffixLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.suffixLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Piece.includes_of_stages,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Embedding_d.reflect_eq,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.joint,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.two_over,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.transport,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LowerJoin_d.map,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Suffix_d.join,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.insert,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.directed,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.compose,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.factor,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.reaches,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.point_lt,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.transfer,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.strict,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.arrow_order,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.adjacent,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.ordered,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.pair_cases,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.fixed,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.fork,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.diagram,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.diagram_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.atlasLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.atlasLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Through.same_last,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.coincide,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.small_contribution,
    `InfinitaryCombinatorics.Jensen.MorassTwo.SourceAtlas.widths,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.piece,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.atlas,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LowerCopy.proper,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.make,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.eq,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.hit,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.ray,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.common,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.below,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Ancestors_d.inj,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ancestor_chain,
    `InfinitaryCombinatorics.Jensen.MorassTwo.large_chain,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.cofinal,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.symm,
    `InfinitaryCombinatorics.Jensen.MorassTwo.TogetherFrom_d.ray,
    `InfinitaryCombinatorics.Jensen.MorassTwo.compare_paths,
    `InfinitaryCombinatorics.Jensen.MorassTwo.automatic_chain,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.source,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.build,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.chain,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LargeAtlas_d.append_lower,
    `InfinitaryCombinatorics.Jensen.MorassTwo.System_d.large_atlas,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ancestorLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ancestorLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.pathLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.pathLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.largeStatement_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.coordinate,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.lift,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.agree,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.compose,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise_eq,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.rise_lt,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.trans,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.single,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.forwards,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Column_d.ext,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.column_set,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.column,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.pair,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.test,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.column_trans,
    `InfinitaryCombinatorics.Jensen.MorassTwo.bounded_omega,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnDescent.common,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnDescent.impossible,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.minimum,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.unique,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.enumerate,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.covers,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.strict,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.same_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.ColumnRank_d.move,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.collapse,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.collapse_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.constant_rank,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Along.constant_values,
    `InfinitaryCombinatorics.Jensen.MorassTwo.projectionAt_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.path,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.constant,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.same_cell,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.assemble,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.rows_iff,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.rows,
    `InfinitaryCombinatorics.Jensen.MorassTwo.LimitProjection.old,
    `InfinitaryCombinatorics.Jensen.MorassTwo.columnLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.columnLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.boundedColumnLaw_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.boundedColumnLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.prepare_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.prepare_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.levelTest_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.levelTest_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.agreement_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.agreement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.mixed_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.operations_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.finite_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.finite_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.restricted_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.seed_exists,
    `InfinitaryCombinatorics.Jensen.MorassTwo.extension_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.extension_in_L_derives,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Panels.atlas,
    `InfinitaryCombinatorics.Jensen.MorassTwo.Resets_d.short,
    `InfinitaryCombinatorics.Jensen.MorassTwo.boundedStatement_iff,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.localStatement_derives,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.statement_derives,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.statement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.Split.assemble,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.singular_split,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.regular_split,
    `InfinitaryCombinatorics.Jensen.StrongGuessing.of_square,
    `InfinitaryCombinatorics.Jensen.Morass.statement_models,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.Network.branch,
    `InfinitaryCombinatorics.Jensen.Morass.Network.agreement,
    `InfinitaryCombinatorics.Jensen.Morass.Network.laws,
    `InfinitaryCombinatorics.Jensen.Morass.Network.sources,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.dense,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.continuous,
    `InfinitaryCombinatorics.Jensen.Morass.Network.companion,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.keep_cofinal,
    `InfinitaryCombinatorics.Jensen.Morass.Network.continuous,
    `InfinitaryCombinatorics.Jensen.Morass.Network.limits,
    `InfinitaryCombinatorics.Jensen.Morass.Network.system,
    `InfinitaryCombinatorics.Jensen.Morass.construct,
    `InfinitaryCombinatorics.Jensen.Morass.statement_derives,
    `InfinitaryCombinatorics.Jensen.Morass.statement_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Approximates.imply,
    `InfinitaryCombinatorics.Jensen.Morass.Approximates.mark,
    `InfinitaryCombinatorics.Jensen.Morass.Approximates.finite,
    `InfinitaryCombinatorics.Jensen.Morass.Approximates.sample,
    `InfinitaryCombinatorics.Jensen.Morass.Approximates.one,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleReduction_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.ExactCaps_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.CutReflection_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.LowerTests_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.Hull_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.SpanComparison_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.Horizon_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.LowerPoint_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.Branches_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.lower_hit,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.limit_hit,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.last_hit,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.source,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.target,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.crossing,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.visit,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.end_pair,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.chart,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.prior,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.back,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.forward,
    `InfinitaryCombinatorics.Jensen.Morass.TraceType_d.value,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.classify,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.strict,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.single,
    `InfinitaryCombinatorics.Jensen.Morass.Track_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.trace_graph,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.height_bound,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.table,
    `InfinitaryCombinatorics.Jensen.Morass.Network.record,
    `InfinitaryCombinatorics.Jensen.Morass.Network.single,
    `InfinitaryCombinatorics.Jensen.Morass.Network.at_edge,
    `InfinitaryCombinatorics.Jensen.Morass.Network.incoming,
    `InfinitaryCombinatorics.Jensen.Morass.Network.visit_iff,
    `InfinitaryCombinatorics.Jensen.Morass.Network.cofinal_iff,
    `InfinitaryCombinatorics.Jensen.Morass.Network.closed,
    `InfinitaryCombinatorics.Jensen.Morass.Network.joint,
    `InfinitaryCombinatorics.Jensen.Morass.Network.cofinal_before,
    `InfinitaryCombinatorics.Jensen.Morass.Network.terminal,
    `InfinitaryCombinatorics.Jensen.Morass.network,
    `InfinitaryCombinatorics.Jensen.Morass.Supported_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSpace.select,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.raw,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.before,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.down,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.visit_stage,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.visit_club,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.at_label,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.keep,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.top_step,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.top_often,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.top_selected,
    `InfinitaryCombinatorics.Jensen.Morass.Numbering_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.RowWidth_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.RowWidth_d.ord,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.selected,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.edge,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.bound,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.ord,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.injective,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.lt,
    `InfinitaryCombinatorics.Jensen.Morass.RowWidth_d.at_rank,
    `InfinitaryCombinatorics.Jensen.Morass.RankAt_d.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.RowWidth_d.of_label,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.width,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.rank,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.narrow,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.top_width,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.below_top,
    `InfinitaryCombinatorics.Jensen.Morass.Selection.widths,
    `InfinitaryCombinatorics.Jensen.Morass.numberedRows_derives,
    `InfinitaryCombinatorics.Jensen.Morass.numberedRows_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.small_layer_club_of_bound,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.small_projection,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.bounds_size,
    `InfinitaryCombinatorics.Jensen.Morass.RawLabel_d.sm,
    `InfinitaryCombinatorics.Jensen.Morass.RawLabel_d.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.raw_top,
    `InfinitaryCombinatorics.Jensen.Morass.label_bound,
    `InfinitaryCombinatorics.Jensen.Morass.label_space,
    `InfinitaryCombinatorics.Jensen.Morass.SourceHeight_d.below,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSpace.wh,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSpace.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSpace.project,
    `InfinitaryCombinatorics.Jensen.Morass.number_subset,
    `InfinitaryCombinatorics.Jensen.Morass.numbered_below,
    `InfinitaryCombinatorics.Jensen.Morass.numbered_small,
    `InfinitaryCombinatorics.Jensen.Morass.restrict_copy,
    `InfinitaryCombinatorics.Jensen.Morass.trace_type,
    `InfinitaryCombinatorics.Jensen.Morass.TraceType_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.TraceType_d.change,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalTrace_d.to_type,
    `InfinitaryCombinatorics.Jensen.Morass.TraceType_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.Descends_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.restrict_trace,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.descend,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSpace.lands,
    `InfinitaryCombinatorics.Jensen.Morass.Descends_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.boundedLabels_derives,
    `InfinitaryCombinatorics.Jensen.Morass.boundedLabels_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.SpanComparison_d.open_reach,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.src,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.cmp,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.seg,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.sub,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.kx,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.ky,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.small,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.capture,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.bound,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.cover_point,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.floor,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.limit,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.contains_carrier,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.full_test,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.full,
    `InfinitaryCombinatorics.Jensen.Morass.Branches_d.agreement,
    `InfinitaryCombinatorics.Jensen.Morass.fixed_carrier,
    `InfinitaryCombinatorics.Jensen.Morass.Enlargement.move_to_trace,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.companion,
    `InfinitaryCombinatorics.Jensen.Morass.FrequentBelow_d.cofinal,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.layer,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.above,
    `InfinitaryCombinatorics.Jensen.Morass.VisitedLayer.hull,
    `InfinitaryCombinatorics.Jensen.Morass.VisitedLayer.contains_seed,
    `InfinitaryCombinatorics.Jensen.Morass.VisitedLayer.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.lower_fixed,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.fixed,
    `InfinitaryCombinatorics.Jensen.Morass.ReducedCut.below,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.reduce,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.exact_slice,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.branches,
    `InfinitaryCombinatorics.Jensen.Morass.compose_copy,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleReduction_d.pull_copy,
    `InfinitaryCombinatorics.Jensen.Morass.ActivePred_d.extend,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.sample,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.exact_bounds,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.reflect,
    `InfinitaryCombinatorics.Jensen.Morass.ContinuousRun.crossing,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.continuous,
    `InfinitaryCombinatorics.Jensen.Morass.crossingEndpoints_derives,
    `InfinitaryCombinatorics.Jensen.Morass.crossingEndpoints_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.least_hit,
    `InfinitaryCombinatorics.Jensen.Morass.HitsSet_d.enlarge,
    `InfinitaryCombinatorics.Jensen.Morass.keep_hits,
    `InfinitaryCombinatorics.Jensen.Morass.KeepsHits_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.CutTest_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.cut_test,
    `InfinitaryCombinatorics.Jensen.Morass.RecoveryStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.recover_stage,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.active_family,
    `InfinitaryCombinatorics.Jensen.Morass.Supplies_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.at_seed,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.brings,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.supplies,
    `InfinitaryCombinatorics.Jensen.Morass.SupplyStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.active_stage,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.supply_stage,
    `InfinitaryCombinatorics.Jensen.Morass.LayerStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.layers,
    `InfinitaryCombinatorics.Jensen.Morass.Primed_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.Primed_d.read,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.primed,
    `InfinitaryCombinatorics.Jensen.Morass.sparse_at,
    `InfinitaryCombinatorics.Jensen.Morass.CarrierStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.BelowStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.BelowStage_d.read,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.carrier_stage,
    `InfinitaryCombinatorics.Jensen.Morass.SeedLadder.below_stage,
    `InfinitaryCombinatorics.Jensen.Morass.HeightStage_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.ladder,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.height_stage,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.later,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.combined,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.witness_step,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.witness_club,
    `InfinitaryCombinatorics.Jensen.Morass.Requests.imply,
    `InfinitaryCombinatorics.Jensen.Morass.Requests.mark,
    `InfinitaryCombinatorics.Jensen.Morass.Requests.take,
    `InfinitaryCombinatorics.Jensen.Morass.CarrierStage_d.collect,
    `InfinitaryCombinatorics.Jensen.Morass.LayerStage_d.collect,
    `InfinitaryCombinatorics.Jensen.Morass.WitnessHull_d.all,
    `InfinitaryCombinatorics.Jensen.Morass.CarrierStage_d.recover,
    `InfinitaryCombinatorics.Jensen.Morass.CarrierStage_d.exact,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.sub,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.bd,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.all,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.floor,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.lower,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.horizon,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.trace_image,
    `InfinitaryCombinatorics.Jensen.Morass.CarrierStage_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.lower_family,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.reflect,
    `InfinitaryCombinatorics.Jensen.Morass.started_slice,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.lower_point,
    `InfinitaryCombinatorics.Jensen.Morass.Witness.crossing,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.crossing_club,
    `InfinitaryCombinatorics.Jensen.Morass.top_archive,
    `InfinitaryCombinatorics.Jensen.Morass.TopArchive.top,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.small_projection,
    `InfinitaryCombinatorics.Jensen.Morass.TopSpan.eventually_contains,
    `InfinitaryCombinatorics.Jensen.Morass.crossingSupply_derives,
    `InfinitaryCombinatorics.Jensen.Morass.crossingSupply_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.window_of_span,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.floor,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.layer,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.lower,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.visible,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.LowerFamily_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.LayerBounds_d.trace,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.small,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.label,
    `InfinitaryCombinatorics.Jensen.Morass.SpanChart.higher,
    `InfinitaryCombinatorics.Jensen.Morass.Horizon_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.lower_point_iff,
    `InfinitaryCombinatorics.Jensen.Morass.image_of_restriction,
    `InfinitaryCombinatorics.Jensen.Morass.copies_of_restriction,
    `InfinitaryCombinatorics.Jensen.Morass.LowerPoint_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.Branches_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.Sample_d.localize,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleReduction_d.localize,
    `InfinitaryCombinatorics.Jensen.Morass.LowerTests_d.localize,
    `InfinitaryCombinatorics.Jensen.Morass.LayerBounds_d.localize,
    `InfinitaryCombinatorics.Jensen.Morass.layer_inside,
    `InfinitaryCombinatorics.Jensen.Morass.slice_mem,
    `InfinitaryCombinatorics.Jensen.Morass.Branches_d.slice,
    `InfinitaryCombinatorics.Jensen.Morass.crossing_iff,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.slice,
    `InfinitaryCombinatorics.Jensen.Morass.Crossing_d.project,
    `InfinitaryCombinatorics.Jensen.Morass.commonChart_derives,
    `InfinitaryCombinatorics.Jensen.Morass.commonChart_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.hull_control,
    `InfinitaryCombinatorics.Jensen.Morass.span_from_below,
    `InfinitaryCombinatorics.Jensen.Morass.first_span_iff_prior,
    `InfinitaryCombinatorics.Jensen.Morass.ActivePred_d.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.ActivePred_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.pull_active_pred,
    `InfinitaryCombinatorics.Jensen.Morass.ActivePred_d.project,
    `InfinitaryCombinatorics.Jensen.Morass.SpanGuard_d.prior,
    `InfinitaryCombinatorics.Jensen.Morass.Started_d.image,
    `InfinitaryCombinatorics.Jensen.Morass.SpanGuard_d.recognize,
    `InfinitaryCombinatorics.Jensen.Morass.project_span,
    `InfinitaryCombinatorics.Jensen.Morass.visible_reduction_iff,
    `InfinitaryCombinatorics.Jensen.Morass.shift_collapse,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleReduction_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleReduction_d.controls,
    `InfinitaryCombinatorics.Jensen.Morass.caps_at_image,
    `InfinitaryCombinatorics.Jensen.Morass.ExactCaps_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.ExactCaps_d.bounds,
    `InfinitaryCombinatorics.Jensen.Morass.CutResponse_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.seed_map,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.lift_copy,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.along,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.lift_edge,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.image,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.project,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.lift_twin,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.push,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.pred_up,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.pred_down,
    `InfinitaryCombinatorics.Jensen.Morass.Sample_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.forward_sample,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.back_sample,
    `InfinitaryCombinatorics.Jensen.Morass.SeedMap.checks,
    `InfinitaryCombinatorics.Jensen.Morass.CutReflection_d.guard,
    `InfinitaryCombinatorics.Jensen.Morass.CutReflection_d.controls,
    `InfinitaryCombinatorics.Jensen.Morass.CutReflection_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.CutReflection_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.Recovery_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.Recovery_d.slice,
    `InfinitaryCombinatorics.Jensen.Morass.Recovery_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.member_trace,
    `InfinitaryCombinatorics.Jensen.Morass.InsideResponse_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.LowerTests_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.SpanComparison_d.condense,
    `InfinitaryCombinatorics.Jensen.Morass.started_iff,
    `InfinitaryCombinatorics.Jensen.Morass.SpanComparison_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.SpanComparison_d.intermediate,
    `InfinitaryCombinatorics.Jensen.Morass.spanFactor_derives,
    `InfinitaryCombinatorics.Jensen.Morass.spanFactor_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.fix_visible_ordinal,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.fixed,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.barrier,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.limit,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.visible,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.cover,
    `InfinitaryCombinatorics.Jensen.Morass.Spans_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.carrier,
    `InfinitaryCombinatorics.Jensen.Morass.span_cut_min,
    `InfinitaryCombinatorics.Jensen.Morass.span_level_min,
    `InfinitaryCombinatorics.Jensen.Morass.first_span,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Generates_d.spans,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.generate,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.standard,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.no_last,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.openCut,
    `InfinitaryCombinatorics.Jensen.Morass.span_of_injection,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.smaller,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.below,
    `InfinitaryCombinatorics.Jensen.Morass.Spans_d.loss,
    `InfinitaryCombinatorics.Jensen.Morass.first_span_of_location,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.bound,
    `InfinitaryCombinatorics.Jensen.Morass.cut_control,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.reach,
    `InfinitaryCombinatorics.Jensen.Morass.FirstSpan_d.continuous_seed,
    `InfinitaryCombinatorics.Jensen.Morass.small_successor,
    `InfinitaryCombinatorics.Jensen.Morass.spanSupply_derives,
    `InfinitaryCombinatorics.Jensen.Morass.spanSupply_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.continuousSeed_derives,
    `InfinitaryCombinatorics.Jensen.Morass.continuousSeed_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.access,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.eval,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.kpair,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.rud,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.witness,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.choose,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.elementary,
    `InfinitaryCombinatorics.Jensen.Morass.index_carrier,
    `InfinitaryCombinatorics.Jensen.Morass.carrier_index,
    `InfinitaryCombinatorics.Jensen.Morass.visible_layer,
    `InfinitaryCombinatorics.Jensen.Morass.indexed_layer_image,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.injection,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.downward,
    `InfinitaryCombinatorics.Jensen.Morass.layerTest_closed,
    `InfinitaryCombinatorics.Jensen.Morass.layerTest_iff,
    `InfinitaryCombinatorics.Jensen.Morass.VisibleLayer.small_iff,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLayer_d.fill,
    `InfinitaryCombinatorics.Jensen.Morass.SmallTrace_d.project,
    `InfinitaryCombinatorics.Jensen.Morass.SmallTrace_d.fill,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.initial,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.companion_of_initial,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.local_companion,
    `InfinitaryCombinatorics.Jensen.Morass.generated_by_ordinals,
    `InfinitaryCombinatorics.Jensen.Morass.small_carrier,
    `InfinitaryCombinatorics.Jensen.Morass.small_transitive_in_layer,
    `InfinitaryCombinatorics.Jensen.Morass.hereditary_layer,
    `InfinitaryCombinatorics.Jensen.Morass.HereditaryLayer_d.adjoin,
    `InfinitaryCombinatorics.Jensen.Morass.HereditaryLayer_d.subsets,
    `InfinitaryCombinatorics.Jensen.Morass.HereditaryLayer_d.relation,
    `InfinitaryCombinatorics.Jensen.Morass.hereditaryLaw_derives,
    `InfinitaryCombinatorics.Jensen.Morass.hereditaryLaw_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Base.closure_points,
    `InfinitaryCombinatorics.Jensen.Morass.small_layer_club,
    `InfinitaryCombinatorics.Jensen.Morass.small_limit_club,
    `InfinitaryCombinatorics.Jensen.Morass.visible_predecessor,
    `InfinitaryCombinatorics.Jensen.Morass.limit_preimage,
    `InfinitaryCombinatorics.Jensen.Morass.SmallLimit_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.SmallTrace_d.supremum,
    `InfinitaryCombinatorics.Jensen.Morass.smallLimitSupply_derives,
    `InfinitaryCombinatorics.Jensen.Morass.smallLimitSupply_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.localEndpoints_derives,
    `InfinitaryCombinatorics.Jensen.Morass.localEndpoints_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.cut_mono,
    `InfinitaryCombinatorics.Jensen.Morass.cut_capture,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.above,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectingHull_d.openCut,
    `InfinitaryCombinatorics.Jensen.Morass.active_above,
    `InfinitaryCombinatorics.Jensen.Morass.common_predecessor,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.sub,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.bound,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.cofinal,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.reflects_between,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.reflects,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.all_of_cofinal,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.cofinal_of_all,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.intermediate,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.move,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectingHull_d.expand,
    `InfinitaryCombinatorics.Jensen.Morass.Expanded.companion,
    `InfinitaryCombinatorics.Jensen.Morass.endpointDichotomy_derives,
    `InfinitaryCombinatorics.Jensen.Morass.endpointDichotomy_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.EarlierTable_d.initial,
    `InfinitaryCombinatorics.Jensen.Morass.EarlierTable_d.generates,
    `InfinitaryCombinatorics.Jensen.Morass.FullStages.step,
    `InfinitaryCombinatorics.Jensen.Morass.FullStages.closed,
    `InfinitaryCombinatorics.Jensen.Morass.FullStages.club,
    `InfinitaryCombinatorics.Jensen.Morass.InjectionTable_d.restrict_image,
    `InfinitaryCombinatorics.Jensen.Morass.InjectionTable_d.loss_below,
    `InfinitaryCombinatorics.Jensen.Morass.before_location,
    `InfinitaryCombinatorics.Jensen.Morass.FullHull_d.free,
    `InfinitaryCombinatorics.Jensen.Morass.FullHull_d.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.table_club,
    `InfinitaryCombinatorics.Jensen.Morass.generatedLocations_derives,
    `InfinitaryCombinatorics.Jensen.Morass.generatedLocations_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.directed,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.before,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalTrace_d.back,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalTrace_d.forward,
    `InfinitaryCombinatorics.Jensen.Morass.copy_members,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalTrace_d.transfer,
    `InfinitaryCombinatorics.Jensen.Morass.RequestedCut_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.image,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.prior,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.lower,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.location,
    `InfinitaryCombinatorics.Jensen.Morass.trace_location,
    `InfinitaryCombinatorics.Jensen.Morass.reflecting_limit,
    `InfinitaryCombinatorics.Jensen.Morass.ordinal_trace,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectingHull_d.condense,
    `InfinitaryCombinatorics.Jensen.Morass.closed_max,
    `InfinitaryCombinatorics.Jensen.Morass.greatest_reflecting_height,
    `InfinitaryCombinatorics.Jensen.Morass.Base.common_stage,
    `InfinitaryCombinatorics.Jensen.Morass.ReflectedBounds_d.full,
    `InfinitaryCombinatorics.Jensen.Morass.Base.stage_of_table,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.requests,
    `InfinitaryCombinatorics.Jensen.Morass.BoundAt_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.cuts,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.points,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.parameters,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.step,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.closed,
    `InfinitaryCombinatorics.Jensen.Morass.BoundStages.club,
    `InfinitaryCombinatorics.Jensen.Morass.location_bounds,
    `InfinitaryCombinatorics.Jensen.Morass.locationClub_derives,
    `InfinitaryCombinatorics.Jensen.Morass.locationClub_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalFamily_d.limit_rows,
    `InfinitaryCombinatorics.Jensen.Morass.limit_segments,
    `InfinitaryCombinatorics.Jensen.Morass.NodeRows.length,
    `InfinitaryCombinatorics.Jensen.Morass.NodeRows.lengths,
    `InfinitaryCombinatorics.Jensen.Morass.EndRule_d.cut,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.live_part,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.frequent,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.demand,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.assemble,
    `InfinitaryCombinatorics.Jensen.Morass.endAssembly_derives,
    `InfinitaryCombinatorics.Jensen.Morass.endAssembly_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.lookup,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.incoming,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.addresses,
    `InfinitaryCombinatorics.Jensen.Morass.Built_d.sites,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.lifts,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.stall,
    `InfinitaryCombinatorics.Jensen.Morass.Ledger_d.prepared,
    `InfinitaryCombinatorics.Jensen.Morass.Built_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.Unchanged_d.comp,
    `InfinitaryCombinatorics.Jensen.Morass.Unchanged_d.record,
    `InfinitaryCombinatorics.Jensen.Morass.Unchanged_d.keep,
    `InfinitaryCombinatorics.Jensen.Morass.record_at,
    `InfinitaryCombinatorics.Jensen.Morass.PlacedRow_d.record,
    `InfinitaryCombinatorics.Jensen.Morass.Depth_d.below,
    `InfinitaryCombinatorics.Jensen.Morass.Built_d.extend,
    `InfinitaryCombinatorics.Jensen.Morass.Base.initial,
    `InfinitaryCombinatorics.Jensen.Morass.Built_d.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.gather,
    `InfinitaryCombinatorics.Jensen.Morass.read_history,
    `InfinitaryCombinatorics.Jensen.Morass.History.continues,
    `InfinitaryCombinatorics.Jensen.Morass.History.at_limit,
    `InfinitaryCombinatorics.Jensen.Morass.Depth_d.strict,
    `InfinitaryCombinatorics.Jensen.Morass.History.next,
    `InfinitaryCombinatorics.Jensen.Morass.History.advance,
    `InfinitaryCombinatorics.Jensen.Morass.ComparisonSystem_d.build,
    `InfinitaryCombinatorics.Jensen.Morass.ComparisonSystem_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.assembly_derives,
    `InfinitaryCombinatorics.Jensen.Morass.assembly_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.realize_with_gates,
    `InfinitaryCombinatorics.Jensen.Morass.Companion_d.cut_record,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.next_cut_record,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.next_stall,
    `InfinitaryCombinatorics.Jensen.Morass.DirectCut_d.with_stall,
    `InfinitaryCombinatorics.Jensen.Morass.Arrow_d.empty,
    `InfinitaryCombinatorics.Jensen.Morass.Arrow_d.weaken,
    `InfinitaryCombinatorics.Jensen.Morass.RowBase.line_step,
    `InfinitaryCombinatorics.Jensen.Morass.RowBase.live_row,
    `InfinitaryCombinatorics.Jensen.Morass.RowBase.direct_row,
    `InfinitaryCombinatorics.Jensen.Morass.RowBase.place,
    `InfinitaryCombinatorics.Jensen.Morass.Branching_d.lower_visit,
    `InfinitaryCombinatorics.Jensen.Morass.ClosedVisits_d.common,
    `InfinitaryCombinatorics.Jensen.Morass.ClosedVisits_d.synchronize,
    `InfinitaryCombinatorics.Jensen.Morass.ClosedVisits_d.last_source,
    `InfinitaryCombinatorics.Jensen.Morass.LastSource_d.cases,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinaryRow_d.demand,
    `InfinitaryCombinatorics.Jensen.Morass.RowBase.step,
    `InfinitaryCombinatorics.Jensen.Morass.comparisonStep_derives,
    `InfinitaryCombinatorics.Jensen.Morass.comparisonStep_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Recurrent_d.mono,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_chain,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_clear,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_room,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_gaps,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_cut,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_extension,
    `InfinitaryCombinatorics.Jensen.Morass.Copies.prepared,
    `InfinitaryCombinatorics.Jensen.Morass.Copies.stall,
    `InfinitaryCombinatorics.Jensen.Morass.Append_d.hit,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadRanks.stall,
    `InfinitaryCombinatorics.Jensen.Morass.Filled_d.share,
    `InfinitaryCombinatorics.Jensen.Morass.StallsAt_d.all,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_stall,
    `InfinitaryCombinatorics.Jensen.Morass.Padded.retain_stall,
    `InfinitaryCombinatorics.Jensen.Morass.Padded.place_stall,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.choose,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.place,
    `InfinitaryCombinatorics.Jensen.Morass.continuousRow_derives,
    `InfinitaryCombinatorics.Jensen.Morass.continuousRow_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Filled_d.value,
    `InfinitaryCombinatorics.Jensen.Morass.Filled_d.concat,
    `InfinitaryCombinatorics.Jensen.Morass.Straight_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.NoHit_d.descend,
    `InfinitaryCombinatorics.Jensen.Morass.Prepared_d.stall,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.project,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.carry,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.unique_projection,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.factor_projection,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_path,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_ray,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_above,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.project_straight,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.cover,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_pull,
    `InfinitaryCombinatorics.Jensen.Morass.Fan.virtual_recurrent,
    `InfinitaryCombinatorics.Jensen.Morass.JumpSite_d.pair_pause,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.higher_pauses,
    `InfinitaryCombinatorics.Jensen.Morass.virtualLimit_derives,
    `InfinitaryCombinatorics.Jensen.Morass.virtualLimit_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.add_mark,
    `InfinitaryCombinatorics.Jensen.Morass.CutLift_d.split,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.rigid_pause,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.pad,
    `InfinitaryCombinatorics.Jensen.Morass.Padded.place,
    `InfinitaryCombinatorics.Jensen.Morass.Prepared_d.first_leg,
    `InfinitaryCombinatorics.Jensen.Morass.FirstLeg_d.gaps,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.agreement,
    `InfinitaryCombinatorics.Jensen.Morass.CutLift_d.ready,
    `InfinitaryCombinatorics.Jensen.Morass.Companion_d.cut,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.first_cut,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.next_cut,
    `InfinitaryCombinatorics.Jensen.Morass.DirectCut_d.choose,
    `InfinitaryCombinatorics.Jensen.Morass.ReadyCut_d.place,
    `InfinitaryCombinatorics.Jensen.Morass.splitRow_derives,
    `InfinitaryCombinatorics.Jensen.Morass.splitRow_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Recurrent_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.Closure_d.recurrent_line,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.recurrent_extension,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.node_laws,
    `InfinitaryCombinatorics.Jensen.Morass.CofinalNode_d.isolated,
    `InfinitaryCombinatorics.Jensen.Morass.JumpSite_d.pause,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.recurrent,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.jumps,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.pauses,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.rank,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadRanks.gaps,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadRanks.lifts,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.realize,
    `InfinitaryCombinatorics.Jensen.Morass.cofinalRow_derives,
    `InfinitaryCombinatorics.Jensen.Morass.cofinalRow_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Prepared_d.thread,
    `InfinitaryCombinatorics.Jensen.Morass.Prepared_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Prepared_d.ray,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.ordered,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.bijection,
    `InfinitaryCombinatorics.Jensen.Morass.ThreadLine.complete,
    `InfinitaryCombinatorics.Jensen.Morass.NodeRows.table,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.branching,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.node_line,
    `InfinitaryCombinatorics.Jensen.Morass.SegmentTable_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.comparisonTop_derives,
    `InfinitaryCombinatorics.Jensen.Morass.comparisonTop_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.View_d.straight,
    `InfinitaryCombinatorics.Jensen.Morass.Stable_d.clear,
    `InfinitaryCombinatorics.Jensen.Morass.Closure_d.straight_room,
    `InfinitaryCombinatorics.Jensen.Morass.Slides_d.straight_room,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.straight_includes,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.preserve,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.limit_extension,
    `InfinitaryCombinatorics.Jensen.Morass.straightLimit_derives,
    `InfinitaryCombinatorics.Jensen.Morass.straightLimit_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Limit.unmarked,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.straight_unique,
    `InfinitaryCombinatorics.Jensen.Morass.Along_d.comp,
    `InfinitaryCombinatorics.Jensen.Morass.Path_d.slide,
    `InfinitaryCombinatorics.Jensen.Morass.Slide_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.Slides_d.line,
    `InfinitaryCombinatorics.Jensen.Morass.Slides_d.small,
    `InfinitaryCombinatorics.Jensen.Morass.Slides_d.room,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.last_extension,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.append,
    `InfinitaryCombinatorics.Jensen.Morass.lastMark_derives,
    `InfinitaryCombinatorics.Jensen.Morass.lastMark_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.TraceRead_d.product,
    `InfinitaryCombinatorics.Jensen.Morass.TraceRead_d.restrict,
    `InfinitaryCombinatorics.Jensen.Morass.TraceRead_d.cancel,
    `InfinitaryCombinatorics.Jensen.Morass.Segment_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Segment_d.compose,
    `InfinitaryCombinatorics.Jensen.Morass.Segment_d.cancel,
    `InfinitaryCombinatorics.Jensen.Morass.MaxMarks_d.downward,
    `InfinitaryCombinatorics.Jensen.Morass.mark_club,
    `InfinitaryCombinatorics.Jensen.Morass.Marking.retain,
    `InfinitaryCombinatorics.Jensen.Morass.Frequent_d.cover,
    `InfinitaryCombinatorics.Jensen.Morass.Marking.keeps,
    `InfinitaryCombinatorics.Jensen.Morass.Marking.transports,
    `InfinitaryCombinatorics.Jensen.Morass.segment_laws,
    `InfinitaryCombinatorics.Jensen.Morass.Marking.system,
    `InfinitaryCombinatorics.Jensen.Morass.segments_derives,
    `InfinitaryCombinatorics.Jensen.Morass.segments_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Rejects_d.excludes,
    `InfinitaryCombinatorics.Jensen.Morass.catalog,
    `InfinitaryCombinatorics.Jensen.Morass.Canonical_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.injection_image,
    `InfinitaryCombinatorics.Jensen.Morass.Catalog_d.collapse,
    `InfinitaryCombinatorics.Jensen.Morass.Catalog_d.read,
    `InfinitaryCombinatorics.Jensen.Morass.selected_read,
    `InfinitaryCombinatorics.Jensen.Morass.TraceRead_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.TraceRead_d.agree,
    `InfinitaryCombinatorics.Jensen.Morass.coordinate_agreement,
    `InfinitaryCombinatorics.Jensen.Morass.canonicalCharts_derives,
    `InfinitaryCombinatorics.Jensen.Morass.canonicalCharts_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.factor_on,
    `InfinitaryCombinatorics.Jensen.Morass.before_in_range,
    `InfinitaryCombinatorics.Jensen.Morass.selected_monotone,
    `InfinitaryCombinatorics.Jensen.Morass.initial_factor,
    `InfinitaryCombinatorics.Jensen.Morass.selected_initial,
    `InfinitaryCombinatorics.Jensen.Morass.factor_prefix_across,
    `InfinitaryCombinatorics.Jensen.Morass.factor_agreement,
    `InfinitaryCombinatorics.Jensen.Morass.factorCharts_derives,
    `InfinitaryCombinatorics.Jensen.Morass.factorCharts_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.capture_via,
    `InfinitaryCombinatorics.Jensen.Morass.reverse_table,
    `InfinitaryCombinatorics.Jensen.Morass.same_trace_below,
    `InfinitaryCombinatorics.Jensen.Morass.shared_prefix,
    `InfinitaryCombinatorics.Jensen.Morass.trace_index,
    `InfinitaryCombinatorics.Jensen.Morass.packed_tables,
    `InfinitaryCombinatorics.Jensen.Morass.selected_agreement,
    `InfinitaryCombinatorics.Jensen.Morass.prefixCharts_derives,
    `InfinitaryCombinatorics.Jensen.Morass.prefixCharts_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.image_bound,
    `InfinitaryCombinatorics.Jensen.Morass.label_row_on_hull,
    `InfinitaryCombinatorics.Jensen.Morass.select_charts,
    `InfinitaryCombinatorics.Jensen.Morass.hull_triple,
    `InfinitaryCombinatorics.Jensen.Morass.packed_capture,
    `InfinitaryCombinatorics.Jensen.Morass.Base.intervals,
    `InfinitaryCombinatorics.Jensen.Morass.LabelRow_d.small_domain,
    `InfinitaryCombinatorics.Jensen.Morass.boundedCharts_derives,
    `InfinitaryCombinatorics.Jensen.Morass.boundedCharts_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.failed_pair,
    `InfinitaryCombinatorics.Jensen.Morass.failures,
    `InfinitaryCombinatorics.Jensen.Morass.Failures_d.protect,
    `InfinitaryCombinatorics.Jensen.Morass.layer_image,
    `InfinitaryCombinatorics.Jensen.Morass.full_chart,
    `InfinitaryCombinatorics.Jensen.Morass.fixed_graph,
    `InfinitaryCombinatorics.Jensen.Morass.reference_layer,
    `InfinitaryCombinatorics.Jensen.Morass.bound_images,
    `InfinitaryCombinatorics.Jensen.Morass.collapseBound_derives,
    `InfinitaryCombinatorics.Jensen.Morass.collapseBound_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.ordinal_chart,
    `InfinitaryCombinatorics.Jensen.Morass.label_row,
    `InfinitaryCombinatorics.Jensen.Morass.LabelRow_d.last,
    `InfinitaryCombinatorics.Jensen.Morass.LabelRow_d.includes,
    `InfinitaryCombinatorics.Jensen.Morass.LabelRow_d.factor,
    `InfinitaryCombinatorics.Jensen.Morass.label_set,
    `InfinitaryCombinatorics.Jensen.Morass.LabelRow_d.endpoint,
    `InfinitaryCombinatorics.Jensen.Morass.EndsAt_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.LabelSet_d.transition,
    `InfinitaryCombinatorics.Jensen.Morass.ordinalRows_derives,
    `InfinitaryCombinatorics.Jensen.Morass.ordinalRows_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.PairMaps_d.anchor,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalFamily_d.pair,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalFamily_d.localCharts,
    `InfinitaryCombinatorics.Jensen.Morass.OrdinalFamily_d.extend,
    `InfinitaryCombinatorics.Jensen.Morass.ordinalExtension_derives,
    `InfinitaryCombinatorics.Jensen.Morass.ordinalExtension_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.injection_table,
    `InfinitaryCombinatorics.Jensen.Morass.InjectionTable_d.recover,
    `InfinitaryCombinatorics.Jensen.Morass.label_parameters,
    `InfinitaryCombinatorics.Jensen.Morass.LabelParameters_d.sub,
    `InfinitaryCombinatorics.Jensen.Morass.TerminalHull_d.nested,
    `InfinitaryCombinatorics.Jensen.Morass.InjectionTable_d.capture,
    `InfinitaryCombinatorics.Jensen.Morass.comparison_ex,
    `InfinitaryCombinatorics.Jensen.Morass.Comparison_d.product,
    `InfinitaryCombinatorics.Jensen.Morass.Comparison_d.compose,
    `InfinitaryCombinatorics.Jensen.Morass.Comparison_d.preserves,
    `InfinitaryCombinatorics.Jensen.Morass.compares,
    `InfinitaryCombinatorics.Jensen.Morass.terminalSystem_derives,
    `InfinitaryCombinatorics.Jensen.Morass.terminalSystem_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Base.finite_seeds,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.small_hull,
    `InfinitaryCombinatorics.Jensen.Morass.Base.bounded,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.step,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.unbounded,
    `InfinitaryCombinatorics.Jensen.Morass.SparseBasis.club,
    `InfinitaryCombinatorics.Jensen.Morass.archived_chart,
    `InfinitaryCombinatorics.Jensen.Morass.clubCharts_derives,
    `InfinitaryCombinatorics.Jensen.Morass.clubCharts_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.source,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.higher_patch,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.linked,
    `InfinitaryCombinatorics.Jensen.Morass.LabelTrace_d.read,
    `InfinitaryCombinatorics.Jensen.Morass.LabelTrace_d.eq,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.traces,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.prescription,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.apart,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.compare_labels,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.separated,
    `InfinitaryCombinatorics.Jensen.Morass.Patches_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.patchTop_derives,
    `InfinitaryCombinatorics.Jensen.Morass.patchTop_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.LocalCharts_d.joint,
    `InfinitaryCombinatorics.Jensen.Morass.LocalCharts_d.directed,
    `InfinitaryCombinatorics.Jensen.Morass.localTop_derives,
    `InfinitaryCombinatorics.Jensen.Morass.localTop_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Covered_d.earlier,
    `InfinitaryCombinatorics.Jensen.Morass.Limit.pull_ray,
    `InfinitaryCombinatorics.Jensen.Morass.Stable_d.pull,
    `InfinitaryCombinatorics.Jensen.Morass.Closure_d.stable_line,
    `InfinitaryCombinatorics.Jensen.Morass.Closure_d.jump_room,
    `InfinitaryCombinatorics.Jensen.Morass.Gate_d.transport,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.carries,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.intermediate,
    `InfinitaryCombinatorics.Jensen.Morass.markedLimit_derives,
    `InfinitaryCombinatorics.Jensen.Morass.markedLimit_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.select_sequence,
    `InfinitaryCombinatorics.Jensen.Morass.Row_d.recode,
    `InfinitaryCombinatorics.Jensen.Morass.Base.codes,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.raise_map,
    `InfinitaryCombinatorics.Jensen.Morass.Splicing.includes,
    `InfinitaryCombinatorics.Jensen.Morass.Limit.union_width,
    `InfinitaryCombinatorics.Jensen.Morass.UnionRow.build,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.next_row,
    `InfinitaryCombinatorics.Jensen.Morass.Limit.direct_row,
    `InfinitaryCombinatorics.Jensen.Morass.Selected_d.recode,
    `InfinitaryCombinatorics.Jensen.Morass.Base.schedule,
    `InfinitaryCombinatorics.Jensen.Morass.Schedule.assemble,
    `InfinitaryCombinatorics.Jensen.Morass.Schedule.all_rows,
    `InfinitaryCombinatorics.Jensen.Morass.Base.lower_diagram,
    `InfinitaryCombinatorics.Jensen.Morass.lowerDiagram_derives,
    `InfinitaryCombinatorics.Jensen.Morass.lowerDiagram_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Product_d.middle,
    `InfinitaryCombinatorics.Jensen.Morass.Product_d.arrow,
    `InfinitaryCombinatorics.Jensen.Morass.Straight_d.comp,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.straighten_last,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.straighten_succ,
    `InfinitaryCombinatorics.Jensen.Morass.Base.split,
    `InfinitaryCombinatorics.Jensen.Morass.Splicing.factor_at,
    `InfinitaryCombinatorics.Jensen.Morass.Splicing.build,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.successor,
    `InfinitaryCombinatorics.Jensen.Morass.successorStep_derives,
    `InfinitaryCombinatorics.Jensen.Morass.successorStep_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Base.start,
    `InfinitaryCombinatorics.Jensen.Morass.Run_d.next,
    `InfinitaryCombinatorics.Jensen.Morass.Base.run,
    `InfinitaryCombinatorics.Jensen.Morass.finiteRuns_derives,
    `InfinitaryCombinatorics.Jensen.Morass.finiteRuns_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.limit_unique,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.diverge,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.straddle,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.fit,
    `InfinitaryCombinatorics.Jensen.Morass.Line.collision,
    `InfinitaryCombinatorics.Jensen.Morass.Line.room_of_branching,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.append_top,
    `InfinitaryCombinatorics.Jensen.Morass.Prescription_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Apart_d.compare,
    `InfinitaryCombinatorics.Jensen.Morass.Separated_d.paths,
    `InfinitaryCombinatorics.Jensen.Morass.Separated_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.cofinalTop_derives,
    `InfinitaryCombinatorics.Jensen.Morass.cofinalTop_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Descent.common,
    `InfinitaryCombinatorics.Jensen.Morass.Descent.impossible,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.minimal,
    `InfinitaryCombinatorics.Jensen.Morass.Closure_d.line,
    `InfinitaryCombinatorics.Jensen.Morass.Line.rank_subset,
    `InfinitaryCombinatorics.Jensen.Morass.Line.tail,
    `InfinitaryCombinatorics.Jensen.Morass.Line.visible,
    `InfinitaryCombinatorics.Jensen.Morass.Line.window,
    `InfinitaryCombinatorics.Jensen.Morass.Window.bound,
    `InfinitaryCombinatorics.Jensen.Morass.Line.room,
    `InfinitaryCombinatorics.Jensen.Morass.Chain_d.complete,
    `InfinitaryCombinatorics.Jensen.Morass.longChain_derives,
    `InfinitaryCombinatorics.Jensen.Morass.longChain_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Line.segment,
    `InfinitaryCombinatorics.Jensen.Morass.Line.small,
    `InfinitaryCombinatorics.Jensen.Morass.Base.next,
    `InfinitaryCombinatorics.Jensen.Morass.Numbered.small_width,
    `InfinitaryCombinatorics.Jensen.Morass.Numbered.terminal,
    `InfinitaryCombinatorics.Jensen.Morass.Append_d.stage,
    `InfinitaryCombinatorics.Jensen.Morass.Line.advance,
    `InfinitaryCombinatorics.Jensen.Morass.Line.complete,
    `InfinitaryCombinatorics.Jensen.Morass.completion_derives,
    `InfinitaryCombinatorics.Jensen.Morass.completion_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.Stage.reaches,
    `InfinitaryCombinatorics.Jensen.Morass.Guide.path,
    `InfinitaryCombinatorics.Jensen.Morass.Path_d.prefix,
    `InfinitaryCombinatorics.Jensen.Morass.Limit.compare,
    `InfinitaryCombinatorics.Jensen.Morass.Shadow_d.lift,
    `InfinitaryCombinatorics.Jensen.Morass.Line.enumerate,
    `InfinitaryCombinatorics.Jensen.Morass.Numbered.read_map,
    `InfinitaryCombinatorics.Jensen.Morass.View_d.raise,
    `InfinitaryCombinatorics.Jensen.Morass.Gate_d.prefix,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.joint,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.split,
    `InfinitaryCombinatorics.Jensen.Morass.Extension.build,
    `InfinitaryCombinatorics.Jensen.Morass.limitStep_derives,
    `InfinitaryCombinatorics.Jensen.Morass.limitStep_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Morass.statement_iff,
    `InfinitaryCombinatorics.Jensen.Morass.Fork_d.agree,
    `InfinitaryCombinatorics.Jensen.Morass.Diagram_d.rigid,
    `InfinitaryCombinatorics.Jensen.Morass.Diagram_d.agree,
    `InfinitaryCombinatorics.Jensen.Morass.By_d.unique,
    `InfinitaryCombinatorics.Jensen.Morass.Counting.limit,
    `InfinitaryCombinatorics.Jensen.Morass.Counting.successor,
    `InfinitaryCombinatorics.Jensen.Morass.Diagram_d.light,
    `InfinitaryCombinatorics.Jensen.Morass.Diagram_d.simplified,
    `InfinitaryCombinatorics.Jensen.Morass.frame_iff,
    `InfinitaryCombinatorics.Jensen.Morass.criterion_derives,
    `InfinitaryCombinatorics.Jensen.Morass.criterion_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Square.ordinal_derives,
    `InfinitaryCombinatorics.Jensen.Square.ordinal_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Square.agreement_derives,
    `InfinitaryCombinatorics.Jensen.Square.outcome_derives,
    `InfinitaryCombinatorics.Jensen.Square.transfer_graph,
    `InfinitaryCombinatorics.Jensen.Square.innerNext_iff,
    `InfinitaryCombinatorics.Jensen.Square.constructible_graph,
    `InfinitaryCombinatorics.Jensen.of_models,
    `InfinitaryCombinatorics.Jensen.Width.wrap_sat,
    `InfinitaryCombinatorics.Jensen.Width.singleton_rows,
    `InfinitaryCombinatorics.Jensen.Width.weak_of_square,
    `InfinitaryCombinatorics.Jensen.Width.limits_sat,
    `InfinitaryCombinatorics.Jensen.Width.admissible_sat,
    `InfinitaryCombinatorics.Jensen.Width.families_sat,
    `InfinitaryCombinatorics.Jensen.Width.implication_models,
    `InfinitaryCombinatorics.Jensen.Width.implication_derives,
    `InfinitaryCombinatorics.Jensen.Width.implication_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Width.select_column,
    `InfinitaryCombinatorics.Jensen.Width.thin_sat,
    `InfinitaryCombinatorics.Jensen.Width.selection_models,
    `InfinitaryCombinatorics.Jensen.Width.selection_in_L_derives,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.fits_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.bounded_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_of_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.cut_unique,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.levels,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.closure_club,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.step_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.step_exists,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.club_levels,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.restrict_fit,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.stable,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.at_cut,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.levels_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.clubLevels_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.initial_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.atCut_sat,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_zfl,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_derives,
    `InfinitaryCombinatorics.Jensen.CollapseLevels.collapse_in_L_derives,
    `InfinitaryCombinatorics.Jensen.System.atRow_sat,
    `InfinitaryCombinatorics.Jensen.System.unique,
    `InfinitaryCombinatorics.Jensen.System.assemble,
    `InfinitaryCombinatorics.Jensen.System.acc_sat,
    `InfinitaryCombinatorics.Jensen.System.trace_sat,
    `InfinitaryCombinatorics.Jensen.System.compatible_sat,
    `InfinitaryCombinatorics.Jensen.System.aligned_sat,
    `InfinitaryCombinatorics.Jensen.System.prepared_sat,
    `InfinitaryCombinatorics.Jensen.System.system_sat,
    `InfinitaryCombinatorics.Jensen.System.assembly_models,
    `InfinitaryCombinatorics.Jensen.System.assembly_derives,
    `InfinitaryCombinatorics.Jensen.System.assembly_in_L_derives,
    `InfinitaryCombinatorics.Jensen.System.generated_iff,
    `InfinitaryCombinatorics.Jensen.System.compatible_of_queries,
    `InfinitaryCombinatorics.Jensen.Thinning.relativize,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Transitions.value_unique,
    `InfinitaryCombinatorics.Jensen.Transitions.pull,
    `InfinitaryCombinatorics.Jensen.Transitions.transitive_image,
    `InfinitaryCombinatorics.Jensen.Transitions.ordinal_image,
    `InfinitaryCombinatorics.Jensen.Transitions.link_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.transition,
    `InfinitaryCombinatorics.Jensen.Transitions.increasing,
    `InfinitaryCombinatorics.Jensen.Transitions.triangle,
    `InfinitaryCombinatorics.Jensen.Transitions.nested_hulls,
    `InfinitaryCombinatorics.Jensen.Transitions.iso_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.map_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.inc_sat,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_models,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_derives,
    `InfinitaryCombinatorics.Jensen.Transitions.transition_in_L_derives,
    `InfinitaryCombinatorics.Jensen.Thinning.label_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.records,
    `InfinitaryCombinatorics.Jensen.Thinning.least_missing,
    `InfinitaryCombinatorics.Jensen.Thinning.Label.unique,
    `InfinitaryCombinatorics.Jensen.Thinning.Label.lt_of_entry,
    `InfinitaryCombinatorics.Jensen.Thinning.first_capture,
    `InfinitaryCombinatorics.Jensen.Thinning.record_cofinal,
    `InfinitaryCombinatorics.Jensen.Thinning.label_strict,
    `InfinitaryCombinatorics.Jensen.Thinning.record_closed,
    `InfinitaryCombinatorics.Jensen.Thinning.record_short,
    `InfinitaryCombinatorics.Jensen.Thinning.records_trace,
    `InfinitaryCombinatorics.Jensen.Thinning.row_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.short_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.record_sat,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_models,
    `InfinitaryCombinatorics.Jensen.Thinning.thinning_derives,
    `InfinitaryCombinatorics.Jensen.pair_condensation,
    `InfinitaryCombinatorics.Jensen.pair_capture_in_L,
    `InfinitaryCombinatorics.Jensen.hull_delta,
    `InfinitaryCombinatorics.Jensen.hull_pick,
    `InfinitaryCombinatorics.Jensen.injection_sat,
    `InfinitaryCombinatorics.Jensen.collapse_injections,
    `InfinitaryCombinatorics.Jensen.hull_downward,
    `InfinitaryCombinatorics.Jensen.collapse_trace,
    `InfinitaryCombinatorics.Jensen.hull_cofinal,
    `InfinitaryCombinatorics.Jensen.capture_hull,
    `InfinitaryCombinatorics.Jensen.capture,
    `InfinitaryCombinatorics.Jensen.numbered,
    `InfinitaryCombinatorics.Jensen.countable_level,
    `InfinitaryCombinatorics.Jensen.numberings,
    `InfinitaryCombinatorics.Jensen.bit_sat,
    `InfinitaryCombinatorics.Jensen.cofinal_sat,
    `InfinitaryCombinatorics.Jensen.club_sat,
    `InfinitaryCombinatorics.Jensen.bad_family,
    `InfinitaryCombinatorics.Jensen.code_targets,
    `InfinitaryCombinatorics.Jensen.hull_output,
    `InfinitaryCombinatorics.Jensen.hull_pair,
    `InfinitaryCombinatorics.Jensen.hull_right,
    `InfinitaryCombinatorics.Jensen.good_column,
    `InfinitaryCombinatorics.Jensen.diamond_sequence,
    `InfinitaryCombinatorics.Jensen.diamondSeq_sat,
    `InfinitaryCombinatorics.Jensen.diamond_sat,
    `InfinitaryCombinatorics.Jensen.diamond_zfl,
    `InfinitaryCombinatorics.Jensen.diamond_in_L,
    `InfinitaryCombinatorics.Jensen.diamond_relativized,
    `InfinitaryCombinatorics.Jensen.diamond_derives,
    `InfinitaryCombinatorics.Jensen.diamond_in_L_derives]
  for root in roots do
    for ax in ← collectAxioms root do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {root}"
  logInfo m!"Checked {roots.size} Jensen theorems with standard axioms only"

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_elab do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for (name, info) in env.constants.toList do
    if (name.toString.splitOn ".").contains "InfinitaryCombinatorics" then
      count := count + 1
      if info.isTheorem then thms := thms + 1
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected dependency {ax} in {name}"
  unless thms > 0 do throwError "No local theorems found"
  logInfo m!"Audited {count} Jensen declarations including {thms} theorem constants"
