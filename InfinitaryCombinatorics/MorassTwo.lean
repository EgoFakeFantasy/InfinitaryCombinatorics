import InfinitaryCombinatorics.Constructible.MorassTwoObstruction
import InfinitaryCombinatorics.Constructible.MorassTwoTowers
import InfinitaryCombinatorics.Constructible.MorassTwoContinuous
import InfinitaryCombinatorics.Constructible.MorassTwoLongTowers
import InfinitaryCombinatorics.Constructible.MorassTwoProjectedTowers
import InfinitaryCombinatorics.Constructible.MorassTwoExtendTower
import InfinitaryCombinatorics.Constructible.MorassTwoSpine
import InfinitaryCombinatorics.Constructible.MorassTwoAtlasDiagram
import InfinitaryCombinatorics.Constructible.MorassTwoLargeAtlas
import InfinitaryCombinatorics.Constructible.MorassTwoColumns
import InfinitaryCombinatorics.Constructible.MorassTwoPanels
import InfinitaryCombinatorics.Constructible.MorassTwoMarks
import InfinitaryCombinatorics.Constructible.MorassTwoReducedLift
import InfinitaryCombinatorics.Constructible.MorassTwoRouted
import InfinitaryCombinatorics.Constructible.MorassTwoDirectPresentation
import InfinitaryCombinatorics.Constructible.MorassTwoJumpOrder
import InfinitaryCombinatorics.Constructible.MorassTwoIndividualRank
import InfinitaryCombinatorics.Constructible.MorassTwoRankFilter
import InfinitaryCombinatorics.Constructible.MorassTwoEndpointPresentation
import InfinitaryCombinatorics.Constructible.MorassTwoCutWitness
import InfinitaryCombinatorics.Constructible.MorassTwoFlexibleTower
import InfinitaryCombinatorics.Constructible.MorassTwoTransportArrows
import InfinitaryCombinatorics.Constructible.MorassTwoGrowingArrows
import InfinitaryCombinatorics.Constructible.MorassTwoNativeEntrances
import InfinitaryCombinatorics.Constructible.MorassTwoDrawingInterpolation
import InfinitaryCombinatorics.Constructible.MorassTwoFactorMarks
import InfinitaryCombinatorics.Constructible.MorassTwoNativeGuide
import InfinitaryCombinatorics.Constructible.MorassTwoNativeExposure
import InfinitaryCombinatorics.Constructible.MorassTwoLinkedDrawing
import InfinitaryCombinatorics.Constructible.MorassTwoNativeShift
import InfinitaryCombinatorics.Constructible.MorassTwoNativeChange
import InfinitaryCombinatorics.Constructible.MorassTwoNativeSites
import InfinitaryCombinatorics.Constructible.MorassTwoBranchRealize
import InfinitaryCombinatorics.Constructible.MorassTwoCrownL
import InfinitaryCombinatorics.Constructible.MorassTwoTwinPlacement
import InfinitaryCombinatorics.Constructible.MorassTwoNativeTwinShift
import InfinitaryCombinatorics.Constructible.MorassTwoNativeWindow
import InfinitaryCombinatorics.Constructible.MorassTwoNativeClosedMarks
import InfinitaryCombinatorics.Constructible.MorassTwoNativePair
import InfinitaryCombinatorics.Constructible.MorassTwoPairEndpointL
import InfinitaryCombinatorics.Constructible.MorassTwoRungL
import InfinitaryCombinatorics.Constructible.MorassTwoBranchL
import InfinitaryCombinatorics.Constructible.MorassTwoAnchorL
import InfinitaryCombinatorics.Constructible.MorassTwoUniversalL
import InfinitaryCombinatorics.Constructible.MorassTwoIntervalL
import InfinitaryCombinatorics.Constructible.MorassTwoLateL
import InfinitaryCombinatorics.Constructible.MorassTwoClockL
import InfinitaryCombinatorics.Constructible.MorassTwoClockCutL
import InfinitaryCombinatorics.Principles.MorassTwo.WidthGap
import InfinitaryCombinatorics.Principles.MorassTwo.Slide
import MorassTwoFinite

/-! # Simplified gap-two morasses

* `MorassTwo.Stages.Simplified` is the native predicate.
* `MorassTwo.Atlas.criterion` assembles the final row from bounded pieces.
* `Jensen.MorassTwo.extension_in_L_derives` constructs the lower
  diagram, with a protected initial segment.
* `levelCompletion_in_L_derives` reduces the upper problem on a marked
  lower diagram to level coverage in one directed family of pieces.
* `widthSeparation_derives` proves a strict width gap on a club.
  `blocked_in_L_derives` applies it to the two diagrams sharing their
  initial segment in `prepare_in_L_derives`. They cannot carry an upper table.
* `towerStep_in_L_derives` extends both diagrams for any prescribed
  lower entrance. `finiteTowers_in_L_derives` starts at zero and
  constructs towers of every internally finite height.
  `Coordinates.tower_iff` reads and writes the same pair of tables.
* `continuous_in_L_derives` closes both tables at a continuous limit
  below κ. `Coordinates.continuous_iff` identifies the prolongations in
  every native reading of the same extended tables.
* `longTowers_in_L_derives` builds one pair of tables realizing all
  indices below κ with prescribed successor requests and direct limits.
  See `Coordinates.long_tower_iff` for its native reading.
* `projectionLaw_derives` projects a normalized upper table in ZF.
  `levelProjection_in_L_derives` applies this to all proper stages.
  `Coordinates.projected_tower_iff` reads the same three tables.
* `spansLaw_derives` and `pivotLaw_derives` recover every left branch
  and the unique first lower arrow of each upper embedding in ZF.
  `extendAll_in_L_derives` continues any tower through all proper indices.
* `spineLaw_derives` selects compatible lower arrows along a club.
  The diagonal jump rules out any eventually continuous endpoint sequence.
* `suffixLaw_derives` gives one lower suffix for all point and arrow
  images across any gap. `atlasLaw_derives` recovers the lower diagram
  laws from a directed covering atlas over an old stage and a table of
  function graphs between ordinal rows.
* `large_in_L_derives_iff` eliminates both terminal rows. It suffices
  to construct a covering atlas on the same graph rows as more than
  κ⁺ distinct complete paths. Pairwise comparability is automatic.
* `columnLaw_derives` characterizes the existence of the vertical
  point rows over a projected limit. `boundedColumnLaw_in_L_derives`
  supplies them when every internal countable sequence is bounded.
* `panelLaw_derives` lifts the point rows to a unique lower diagram
  below the projected endpoint and constructs a covering atlas.
  `boundedPanelLaw_in_L_derives` discharges the well-order condition
  under internal boundedness of countable sequences.
* `markLaw_derives` tests the number of paths with one old point,
  even on any prescribed stationary set. `markedCompletion_in_L_derives`
  fills both terminal rows from a sufficiently large family of supports.
* `resetLaw_derives` preserves the exact ordinary projection through
  a limit with cofinal resets. `smallLiftLaw_in_L_derives` returns a
  small tower after selecting one terminal code per action.
* `matchStep_in_L_derives` lifts a prescribed successor. For a fixed
  ordinary diagram with cofinal resets, `routeLaw_in_L_derives` gives
  all proper stages or a first ill-founded column at a width jump.
* `minimumLaw_derives` handles arbitrary limit cofinalities when the
  positive entrances are inclusions. `directConstruction_in_L_derives`
  realizes the upper diagram through its top over a prescribed projection
  with cofinal resets. The direct lower end has width κ⁺. A gap-two
  morass needs width κ⁺⁺ there.
* `jumpLaw_derives` gives the exact jump criterion for all the point
  rows over a projection with limit lower height. In L,
  `Universe.induced_iff_wellFoundedJumps_in_L` reads this as external
  well-foundedness of the jump relations on the same codes.
* `rankCriterion_in_L_derives` reduces existence to arbitrarily high
  single path ranks, even with different projections for different
  ranks. `Universe.individualRanks_iff_joint` counts coded predecessors.
* `rankOrderLaw_derives` compares full path ranks by stationary
  coordinate comparisons, even across different narrow diagrams.
  `initialRanks_in_L_derives` realizes every rank below κ⁺.
  `firstBoundary_derives` tests κ⁺ by a single climbing mark.
* `endpointConstruction_in_L_derives` lifts an ordinary morass in L.
  The induced row at x has width x+1. The identity path has rank θ = κ⁺,
  and all ranks through θ occur in one diagram. The completed system
  has last width θ+1, the ordinal successor.
* `finiteEntrances_in_L_derives` realizes any internally finite set
  of input gaps on one right entrance. `cutBlocks_in_L_derives` also
  preserves an ordinary projection with matching resets and final cut.
* `commonPanelsLaw_derives` computes the limit panels in ZF.
  `freeFrontLaw_in_L_derives` lifts any admissible last lower row
  over a rooted continuous limit with cofinal resets. One upper
  family works for every compatible continuous projection.
* `frozenOrder_derives` well-orders the paths of a cofinal system
  of maps fixing earlier omissions. With row bounds,
  `transportLift_in_L_derives` constructs both limit rows and all
  the commuting terminal arrows, with exactly the earlier gaps.
* `growingLaw_in_L_derives` adds the least missing entrance gap
  and completes cofinal chains of partial entrances, with one
  upper construction and the exact union of earlier gap sets.
* `allEntrances_in_L_derives` installs any internal set of gaps
  on one later right branch of a rooted tower. The partial tower
  can subsequently be extended through all proper stages.
* `interpolationLaw_in_L_derives` factors an actual entrance as
  $m = g ∘ t$ for a prescribed internal order embedding $t$,
  with exactly the gaps of $t$.
* `roomLaw_in_L_derives` installs a single entrance and a table
  answering all compatible marked charts of bounded length,
  including the incoming arrows of the old endpoint.
* `transportCriterion_derives` tests the order on paths that meet a gap.
  `guideLimit_in_L_derives` completes a narrow chain once for all
  compatible systems of moving ordinal labels.
* `exposureTest_in_L_derives` reduces the small limit lift
  to one ancestor path when all terminal jump values agree.
* `foldLift_in_L_derives` identifies the first new horizontal row
  of a projected lift with the completion of its matching path system.
* `shiftLaw_in_L_derives` constructs the projected terminal row and
  the horizontal test from pairwise shifts in a small open tower.
* `changeLaw_in_L_derives` and `changeLimitLaw_in_L_derives` realize
  small marked comparisons at successors and close a covered cone at a limit.
* `siteLaw_in_L_derives` realizes a continuous chain of marked orders
  from its initial site in one tower, with a common pair of tables at length κ.
* `forestLaw_in_L_derives` builds a common tower for a branching diagram
  of at most κ vertices and supplies the initial marking.
* `crownLaw_in_L_derives` reaches the critical row κ with every marking
  order below the internal κ⁺ and proves the converse bound.
* `twinLaw_in_L_derives` realizes two prescribed comparisons on one
  upper embedding, including the jumps inherited at the later row.
* `twinShiftLaw_in_L_derives` completes a cofinal two-track projection
  and reduces lifting it to two columns.
* `windowLaw_in_L_derives` lifts a cofinal marked run with two actual
  right splits per interval, including countable cofinality.
* `twinLimitLaw_in_L_derives` constructs both terminal marks and puts
  the two pullback squares on the same upper leg at every earlier site.
* `pairLaw_in_L_derives` constructs a common tower for two continuous
  ordinal diagrams of the same length at most κ, with simultaneous pullbacks.
* `pairTopLaw_in_L_derives` realizes both cone tips at time κ and
  computes their joint spectrum with respect to the successor cardinal in L.
* `horizontalLimitLaw_in_L_derives` constructs all horizontal maps
  between the two terminal coordinates from their unique earlier histories.
* `towerBranchLaw_in_L_derives` computes the first difference of two
  horizontal maps after transport, and shows that every old gap survives.
* `anchorLaw_in_L_derives` puts marks of any prescribed order type
  below the successor cardinal inside the gaps of a single horizontal map.
* `universalLaw_in_L_derives` realizes every coded suborder of a chosen
  ordinal on one terminal horizontal map.
* `rowIntervalLaw_in_L_derives` builds the induced limit from interval
  comparisons at late jumps, including at countable cofinality.
* `lateGapLaw_in_L_derives` gives one terminal arrow with arbitrarily late
  factorizations and permanently skipped marks of cofinality κ.
* `clockLaw_in_L_derives` realizes all coded continuous plans of length κ
  and fixed terminal width γ over one tower, with pullbacks at every pair of levels.
* `clockCutLaw_in_L_derives` reflects the original endpoints and their cofinalities
  at every intermediate limit in the same realization.
* `Jensen.MorassTwo.bounded_in_L_derives_iff` reduces the existence
  statement to one using proper stages and bounded pieces.

The simultaneous construction of the required jumps and terminal pieces in L remains open.
See `docs/MorassTwo.md` for the proof boundaries.
-/
