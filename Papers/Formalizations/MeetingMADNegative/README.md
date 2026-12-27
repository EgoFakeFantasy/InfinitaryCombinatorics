# Meeting MAD: fixed-summable negative-model formalization

The code here uses the existing InfinitaryCombinatorics ideal and Katětov
definitions. The intended endpoint is the fixed-weight rich-packet
construction, not a surrogate in which the source ideal changes after
forcing.

## Verified combinatorial and forcing-preorder stages

* **FiniteMenus / OrderedInsertion / RichLift**: greedy distinct
  representatives of high menu members, exact ordered insertion, and
  re-description of the same literal packet.
* **SelectiveCarrier / SelectiveSpacing / RichHomogenization /
  CountablePoison**: finite-arity Ramsey thinning, common tail carrier,
  all finite anchor gap budgets and one old actor for the entire
  countable literal menu array.
* **RichMinimum / RankFront / TreeBudget / BudgetCondition /
  BudgetGraft / ActualFront**: exact minimum-budget homogeneous
  successor sets, genuinely well-founded fronts, direct uniform-tail
  theorem, weighted all-branch conditionhood, and actual dense and
  finite-decision fronts with uniform-budget leaf subtrees.
* **BudgetPoisonTree / OldActorBudget / InitialCondition**: actual pure
  tree refinements, one old actor hitting all high menus, exact
  minimum-budget bound, old actor avoidance and literal fixed arities.
* **BudgetFusion / ActualFusion / LevelRefinement**: countable fusion,
  literal stabilized tree and branchwise summability through exact
  post-front cost receipts.
* **SelectiveSlalom**: arbitrary finite-valued maps on fixed-arity
  rich packet successor sets have a same-budget local slalom.
* **Budget / MenuReceipt / PoisonPreservation / FixedWeightRows /
  NativeKatetov / ExhTransfer**: name-specific permanent poison
  preservation, the partition of the **entire** fixed source into
  finite intervals, preimages of every generator and finite set,
  the actual original summable ideal Katětov reduction, and transfer
  to a proper tall exhaustion ideal from its lsc submeasure.

* **CountablePredense / LevelRead / ReadFusion**: countably many actual
  selected leaf conditions, node-dependent pure reads and simultaneous
  all-node read fusion.
* **BooleanPacket / BooleanLaver / BooleanBlocks**: the actual
  regular-open Boolean completion of the weighted rich-tree preorder;
  its literal generic packet partition name; finite pure decision;
  localization of every bounded partition name at any prescribed
  growing eventual slalom width.
* **SelectiveSupply**: under CH, an actual nonprincipal selective
  ultrafilter disjoint from an infinite native AD family.
* **BooleanOldBudget**: the actual completion forces finite weighted
  preimage sum for each old actor, via bounded finite partial sums.
* **BooleanRows / StemBudget / BooleanPoison**: arbitrary target-real Boolean
  names forced AD to all old actors have summable preimages in the same
  actual regular-open completion, with no ground-name restriction.
* **BooleanMenuPoison / TailRows / RelativeFiniteLaverInterface /
  TailPoison**: actual arbitrary intermediate menu-name poison and
  arbitrary final target-real weighted summability under an actual
  complete Boolean map with the exact relative finite-name Laver
  property. The tail localization hypothesis is explicit.

* **BudgetSize / ProperBudget / BudgetLaverProperty**: the actual
  forcing has cardinality at most continuum, is proper on a club of
  countable traces, and its regular-open completion has the native
  absolute LaverProperty on all bounded natural names.
* **GroundLaverBridge**: ordinary whole-extension Laver implies the
  relative capture interface for fixed ground finite alphabets.
* **TailOldActor / TailAllActors**: old actor sum transfer and the
  exhaustive Boolean equal-old-or-AD case split for every arbitrary
  final actor name.
* **BooleanKatetovMap / BooleanSummableIdeal**: the actual packet name
  defines a total point-map name, literal preimage membership, exact
  bounded partial-sum value, and finite-union/subset closure.
* **FixedSourcePackage / GeneratedIdealName**: one complete ambient
  CH local factor with fixed tall summable source, actual properness,
  size, Laver, and every named generated-ideal member reduced via the
  same whole-domain packet-map name, conditional on the explicit
  complete-map Laver hypothesis for the tail.
The entry module is Formalizations.MeetingMADNegative. Check the
project with its pinned toolchain and lake build PaperResults. The
individual new files include their own axiom checks.

## Scope

The finite/menu, cost, rich-tree, fusion and reduction theorems are
actual Lean statements. This ambient one-factor entry module does
not by itself prove the global relative consistency theorem.

The separate native construction is now complete for the fixed
canonical dyadic source; see
`Formalizations.MeetingMADNegativeInner.NativeFinalRelativeConsistency`
and the adjacent native README. It supplies the actual model-level
countable-support iteration, constructible diamond bookkeeping,
and syntactic Con(ZFC) endpoint with no inner measurable.
This does not turn the ambient arbitrary-source one-factor theorem
into a global result for all final source ideals.

