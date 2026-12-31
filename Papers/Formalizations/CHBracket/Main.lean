import Formalizations.CHBracket.RamseyComparison
import Formalizations.CHBracket.RamseySharpness
import Formalizations.CHBracket.OverZFC
import Formalizations.CHBracket.EdgeImages
import Formalizations.CHBracket.JointModels
import Formalizations.CHBracket.ObjectGround
import Formalizations.CHBracket.CohenObject
import Formalizations.CHBracket.StrongSentence
import Formalizations.CHBracket.SyntacticTransfer
import Formalizations.CHBracket.SupplyModels
import Formalizations.CHBracket.DiagramModels
import Formalizations.CHBracket.PreparedModels
import Formalizations.CHBracket.MixedModels
import Formalizations.CHBracket.MixedContinuum
import Formalizations.CHBracket.MixedCuts
import Formalizations.CHBracket.MixedHom
import Formalizations.CHBracket.MixedAssignments
import Formalizations.CHBracket.ColorReduction
import Formalizations.CHBracket.MixedQuotient
import Formalizations.CHBracket.MixedTransfer
import Formalizations.CHBracket.MeasureAbove
import Formalizations.CHBracket.MixedReflection
import Formalizations.CHBracket.MixedClauses
import Formalizations.CHBracket.PrefixCapture
import Formalizations.CHBracket.MixedLast
import Formalizations.CHBracket.RowSacksProperty
import Formalizations.CHBracket.GroundTestReduction
import Formalizations.CHBracket.MixedPools
import Formalizations.CHBracket.MixedStates
import Formalizations.CHBracket.MixedFronts
import Formalizations.CHBracket.MixedCombine
import Formalizations.CHBracket.MixedRootOrder
import Formalizations.CHBracket.TreeGradesTop
import Formalizations.CHBracket.FactorIdentity
import Formalizations.CHBracket.GradedReduction
import Formalizations.CHBracket.FusionTop
import Formalizations.CHBracket.MixedGradePatch
import Formalizations.CHBracket.StageTop
import Formalizations.CHBracket.MixedTailFusion
import Formalizations.CHBracket.TailReduction
import Formalizations.CHBracket.FrontDensity
import Formalizations.CHBracket.ArrayReading
import Formalizations.CHBracket.MixedReadingTree
import Formalizations.CHBracket.MixedArrayFusion
import Formalizations.CHBracket.MixedPruning
import Formalizations.CHBracket.SelectionRectangles
import Formalizations.CHBracket.MixedConfigurations
import Formalizations.CHBracket.MixedGoodTree
import Formalizations.CHBracket.MixedSeeds
import Formalizations.CHBracket.MixedEscape
import Formalizations.CHBracket.MixedRegisters
import Formalizations.CHBracket.StrongRelative
import Formalizations.CHBracket.StrongSplits
import Formalizations.CHBracket.CohenStep
import Formalizations.CHBracket.StrongDiagram
import Formalizations.CHBracket.EmbeddingAlternatives
import Formalizations.CHBracket.StrongEquivalence
import Formalizations.CHBracket.MeasurableRelative
import Formalizations.CHBracket.StrongQuestion
import Formalizations.CHBracket.StrongPointwise
import Formalizations.CHBracket.ForkCriterion
import Formalizations.CHBracket.RankedTests
import Formalizations.CHBracket.ListedSelection
import Formalizations.CHBracket.FailureTable
import Formalizations.CHBracket.RamseyResult
import Formalizations.CHBracket.SharpIteration

/-!
# The square-bracket question at the second uncountable cardinal

Author: Haoxuan Ye

For the original question with the elementary embedding hypothesis,
see `question_10_1_from_embeddings` in `StrongQuestion`.

For the first-order forcing derivation and relative consistency from
syntactic consistency alone see `Object.Joint.strong_derivation`,
`Object.Joint.relative_extension` and `Object.Joint.relative_independence`
in `StrongRelative`. The graded selection theorem is `Object.Joint.graded_selection`.

For both forcing predictions over one enumerated ground see
`Object.Joint.strong_alternatives` and `Object.Joint.relative_fork` in
`StrongAlternatives`. The comparison over the ground and preservation
of all internal ordinals are in `Object.Joint.relative_diagram`.

For the strongly Ramsey supplement with an ambient cardinal see `Object.Joint.strong_answer`,
`Object.Joint.ground_and_extensions` and
`Object.Joint.stronglyRamsey_presentations`.

For functions on two-element subsets, start at `EdgeImages.question_on_pairs`.
The same two models witness `Object.Joint.measurable`. In the negative case
`Object.Joint.all_presentations` gives the Boolean statement at every nonzero
condition of every presentation of the specified iteration.

The omega-one Ramsey formulations yield those same conditions in
`Cubical.Ramsey.OmegaOneRamsey.sectionNine` and
`Cubical.Ramsey.OmegaOneRamseyFilter.sectionNine`. Their equivalence
is `Cubical.Ramsey.omegaOne_iff_filter`. The result for the iteration
is `Object.Unordered.omegaOne_iteration`. For the original starting
hypothesis see `Cubical.IsMeasurable.all_sources`.

The three conditions of §9.1 are stated in `Cubical.Ramsey.SectionNine`.
See `Object.Unordered.sectionNine` for the countable-support iteration,
`Object.Unordered.sectionNine_independence` for the model statements,
and `Object.Unordered.local_iteration` for the reduced hypotheses.

The strongly Ramsey version of §9 appears in
`Object.Unordered.ramsey_independence`, `Object.Unordered.ramsey_counterexample`
and `Object.Unordered.ramsey_iteration`. The implication between the
hypotheses is `Cubical.IsMeasurable.stronglyRamsey`.

The independence theorem for functions on unordered pairs is
`Object.Unordered.independence`. The relation version is
`Object.independence`. Their equivalence in ZF appears in
`Object.Unordered.conversions`. See `Native.literal` and
`Native.measure_sentence` for the comparison with the graph universe.
`Object.Unordered.counterexample` includes the single-set omission
of a whole residue class checked in `Native.literal_residues`.

`Object.iteration_result` and `Cubical.CS.compareCharts` compare
the forcings at every cut. The reverse implication and the optimal
finite bound are checked in `Object.strong_imp_notCH` and
`Object.measurable_sharp`. See the project README for the proof map.
-/
