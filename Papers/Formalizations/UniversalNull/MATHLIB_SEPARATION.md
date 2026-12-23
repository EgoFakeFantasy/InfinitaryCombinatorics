# Strict separation by one Boolean completion

## Scope

The target is the strict inequality in Goto's Question 6.3. The proof uses an index set $I$ given by a name for the ground labels. The two statements about $I$ are evaluated in a single model.

* Some $I$-indexed family of Haar outer null sets has a union of positive Haar outer measure.
* Every $I$-indexed family of universally outer null sets has universally outer null union.

These give $\operatorname{add}(\mathcal N)\le |I|<\operatorname{add}(\mathcal{UN})$. The cardinality in the middle is computed **inside the final model**. Nothing requires this cardinal to stay equal to the ground continuum. This removes several cardinal calculations from the proof. For the three-successor configuration in the [manuscript](Manuscript/separation-en.tex), see the [product construction without arithmetic assumptions](PRODUCT.md) or the [calculation for the first coordinate alone](SPECTRUM.md).

The main theorem [project_extension](ProjectConclusion.lean) gives both least cardinals in one proper generic extension, using [the original measure definitions](#original-measure-definitions). For the interpretation inside an actual generic extension, see [the construction of the model](#an-actual-extension). The statement `cardinalGap_top` in [CardinalConclusion](CardinalConclusion.lean) is closed and has no forcing-existence hypothesis. The statement `common_model` includes both the indexed test and the strict comparison in one structure. The strict comparison is available independently of the more specific spectrum. See [logical strength](#logical-strength-and-reuse) for what these results use from the metatheory.

## How to read the statements

All names below are relative to `InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn`.

| Entry | Mathematical content |
| --- | --- |
| [ProjectConclusion](ProjectConclusion.lean) | The explicit set forcing, its Boolean value for the original measure predicates, the generic extension and consistency in Lean. |
| [ProjectSentence](ProjectSentence.lean) | The closed sentence `projectGap` asserts the strict inequality with no prescribed values. |
| [ProjectCalibration](ProjectCalibration.lean) | The two-valued reading of this sentence is equivalent to strict inequality for the ordinary ideals. |
| [ProjectLaws](ProjectLaws.lean) | Both the original Borel formulation and the conull injection formulation agree with the measure test on arbitrary subsets. |
| [SeparationExtension](SeparationExtension.lean) | The internal cardinal bounds, closure at the first uncountable cardinal and the null hull test. |
| [PaperExtension](PaperExtension.lean) | The chart and all-laws versions of the seven cardinal values in one extension with the indicated ground arithmetic. |
| [HighExtension](HighExtension.lean) | The continuum is at least the third uncountable cardinal and equals the covering number of the universal null ideal. |
| [FirstConclusion](FirstConclusion.lean) | Under ground CH the smaller minimum equals the first uncountable cardinal in the extension. |
| [LibraryConclusion](LibraryConclusion.lean) | In one generic extension `CantorMass.Add_d` holds at the smaller cardinal. The larger cardinal is the first failure of closure for the universal ideal. |
| [FinalExtension](FinalExtension.lean) | The proper extension, its two least cardinals, and `StandardWorld.strict.unions`, with the law quantifier expanded. |
| [GenericConclusion](GenericConclusion.lean) | An actual generic and the transitive, countable range of the evaluation of names over a reflected ground. |
| [ModelGap](ModelGap.lean) | In every externally well-founded ZFC model the first-order sentence is equivalent to the comparison using coded Borel measures and coded open covers. |
| [WitnessReduction](WitnessReduction.lean) | Consistency transfer through a single forcing-existence sentence over arbitrary countable grounds. The derivability criterion specifies the additional object-theory obligation. |
| [SetConclusion](SetConclusion.lean) | The coded forcing preorder and its completion both live in `Type 0`. The two sentences have truth value one on this same completion. |
| [ClassicalConclusion](ClassicalConclusion.lean) | On the two-element algebra the closed cardinal sentence is equivalent to strict inequality for the library's two ideals. |
| [BooleanSeparation](BooleanSeparation.lean) | The original regular-open presentation is nontrivial. The two union statements hold for the comparison tables used in the construction. |
| [EncodedUnions](EncodedUnions.lean) | It suffices to assume universality for genuine probability codes, with all rational comparisons. |
| [NullValues](NullValues.lean) | The internal universal test agrees below every Boolean value with the test on all valid codes. |
| [FinalFamilies](FinalFamilies.lean) | Arbitrary relations in the quotient give the required families of names. The ordinary counterexample is a single internal relation. |
| [StrictConsistency](StrictConsistency.lean) | The sentence expressed using the common index is true with value one. |
| [CardinalLanguage](CardinalLanguage.lean) | The second sentence quantifies over the two actual ideals and their least bad cardinals. |
| [InternalAdditivity](InternalAdditivity.lean) | The implication from the indexed assertion with prefix cells to the second sentence is a Project deduction in ZFC. |
| [CardinalConclusion](CardinalConclusion.lean) | Boolean truth one, a model of the extended theory and syntactic consistency of that theory in Lean's metatheory. |
| [OrdinaryIdeals](OrdinaryIdeals.lean) | The corresponding classical comparison uses the repository's additivity invariant and mathlib outer measure on arbitrary subsets. |

## Which probabilities and which sets?

The space is the full internal power set of $\omega$. A point is represented by its sequence of bits. [WindowLanguage](WindowLanguage.lean) requires every member of $C$ to depend on a finite initial segment and requires the bit tests, complements and finite unions. Consequently $C$ consists of exactly the clopens. A cell at depth $j$ fixes coordinates $0,\ldots,j$, and its measure budget is $2^{-(j+1)}$.

[ScaleLanguage](ScaleLanguage.lean) specifies the additive ordered rationals with a positive unit $o$. The relation for $y=nx$ is the intersection test against all relations containing $(0,0)$ and closed under $(i,r)\mapsto(i+1,r+x)$. The graph of recursion is itself such a relation, and induction gives the converse. Every positive denominator has a reciprocal and every $x$ satisfies $nx+mo=ko$ for some naturals $n>0,m,k$. Thus the map from the rationals sending $1$ to $o$ exists, is unique by torsion freeness, is order preserving and is onto. The designated sequence of successive halves starts at $o/2$.

[ProbabilityLanguage](ProbabilityLanguage.lean) quantifies over an arbitrary set $t$. Its relevant entries are pairs $(W,q)$ with $W\in C$ and $q\in\mathbb Q$. The intended meaning is $\mu(W)\le q$. A closed upper cut contains every $q\ge 1$, contains no $q<0$, and contains $q$ exactly when it contains every larger rational. Upper and strict lower tests for disjoint sums force equality of masses under disjoint unions. The mass of the whole space is one.

* [ClopenExtension](ClopenExtension.lean) uses compactness to see that a decreasing sequence of clopens with empty intersection is eventually empty. The additive content therefore extends to a Borel measure.
* [FiniteCoordinates](FiniteCoordinates.lean) shows that absence of atoms is equivalent to arbitrarily small uniform bounds on all cells at a sufficiently large depth.
* [ProbabilityCuts](ProbabilityCuts.lean) proves the two directions of the code characterization. [FairUniqueness](FairUniqueness.lean) identifies the fair code uniquely by matching bounds at every depth. Translation invariance under bitwise addition is in [FairProduct](FairProduct.lean).
* [OuterLanguage](OuterLanguage.lean) allows a different open cover at every precision and for every probability. A cover is given by clopens closed under finite union, all within budget. Only the clopen entries of the cover matter. Enumerating them and taking successive finite unions bounds the measure of the open union. Conversely any outer null set has such covers. See [ClopenCovers](ClopenCovers.lean).
* [OrdinaryIdeals](OrdinaryIdeals.lean) gives the classical equivalence with the test against **every** atomless Borel probability, also with a Borel hull chosen separately for each measure, and with the conull injection formulation from [Transport](Transport.lean).

These classical equivalences are mathlib theorems. The intermediate sentence `cardinalGap` uses the displayed clopen definitions directly. The final sentence `projectGap` uses the original law predicate. It does not refer to a truth predicate or to Lean's type of measures.

## Checking the sentence in both directions

The theorem `classical_cardinalGap_iff` in [ClassicalConclusion](ClassicalConclusion.lean) has the following statement.

```lean
Boolean.sentence Prop cardinalGap = ⊤ ↔
  additivity haarIdeal < additivity universalIdeal
```

From right to left [TrivialSeparation](TrivialSeparation.lean) uses a family witnessing the first minimum as a common index and applies the same internal comparison as in the forcing argument. The converse starts with arbitrary existential witnesses in the closed sentence. [RigidWindows](RigidWindows.lean) identifies the clopens by expressing any set determined at a fixed depth as a finite union of cells. [ScaleRecover](ScaleRecover.lean) constructs the additive order isomorphism fixing the positive unit. [ScaleBudgets](ScaleBudgets.lean) identifies the specified sequence of halves. After these identifications [RigidLaws](RigidLaws.lean), [RigidCovers](RigidCovers.lean) and [RigidIdeals](RigidIdeals.lean) recover the two ideals.

Let $F$ be a bad family of the first minimum size in this interpretation. [FamilyTrace](FamilyTrace.lean) reads $F$ as an external family of subsets of Cantor space, preserving its union. Conversely [FamilyLift](FamilyLift.lean) writes an arbitrary family indexed by that trace as one internal relation. Its range has size at most that of $F$ internally. The second minimum precludes a bad universal family of this size. The trace therefore bounds the first additivity from above and the second strictly from below.

This calibration concerns the full hierarchy of names over the two-element algebra. It gives no identification of all the reals in an arbitrary quotient with the reals of the ambient metatheory. The proof for general algebras works directly with internal names.

## From arbitrary names to Boolean comparisons

For a complete Boolean algebra $B$, an arbitrary real name is read as $x\colon\omega\to B$. A set name assigns to each such $x$ its membership value and respects Boolean equality on every condition. [PowerNames](PowerNames.lean) and [ArchivedSets](ArchivedSets.lean) give the converse constructions. Neither the sets nor the families are assumed Borel.

The proof keeps two readings distinct. A Boolean value is interpreted at **every** ultrafilter in the full quotient of names. Separately, countably many clopen and rational tests can be interpreted simultaneously on a residual subset of the Stone space. The residual set may depend on the code. An arbitrary ultrafilter need not preserve countable joins. [PackedNames](PackedNames.lean) uses the library's bounded quantifier theorem, based on fullness, to handle mixed members of a list. Only after this computation does [ResidualReading](ResidualReading.lean) reduce countably many tests to pointwise assertions.

In particular a law may satisfy the probability axioms only below $p$. [CutTable](CutTable.lean) retains that table on $p$ and uses the fair table on its complement. [LevelEquivalence](LevelEquivalence.lean) proves that local covers are unchanged by this patch. [DiffuseNames](DiffuseNames.lean) reads validity for an arbitrary internal set of pairs. The theorem `allLaws_value` in [NullValues](NullValues.lean) quantifies over all names and all smaller conditions. Thus no ground list of measures is used.

[IndexedRelations](IndexedRelations.lean) reads each fiber of an arbitrary relation on $I$ and the Cantor space. Its total set is the Boolean union of those fibers, including at quotient points with mixed indices. [IndexedSeparation](IndexedSeparation.lean) and [FinalFamilies](FinalFamilies.lean) apply universal closure on the Boolean value where the premise holds. This is needed even if that premise fails on the complementary condition.

## An actual extension

The theorem `final_extension` in [FinalExtension](FinalExtension.lean) produces a ground $G$, a generic $U$ over $G$, and an interpretation of the Cantor space in $V=G[U]$. The theorem `library_extension` in [LibraryConclusion](LibraryConclusion.lean) uses the original library definition of Haar additivity for this same construction. All cardinal comparisons are internal.

### From Boolean values to a generic

[GroundLabels](GroundLabels.lean) realizes the abstract algebra, order and zero inside the well-founded small-graph model. [GroundNames](GroundNames.lean) replaces each immediate name entry by the Kuratowski pair of the translated child and its weight. Conversely, external well-founded induction recovers a Boolean name from **any** internal forcing name. Pair entries lie several membership steps below the parent. The induction uses the transitive closure of membership.

[GroundAtomic](GroundAtomic.lean) compares equality and membership by recursion. [GroundOperations](GroundOperations.lean) compares the propositional operations and both quantifiers. At every positive condition $p$, [GroundTruth](GroundTruth.lean) proves

$$
 p\Vdash\varphi \quad\Longleftrightarrow\quad p\leq \lVert\varphi\rVert .
$$

For the quantifiers one needs both directions of the name correspondence. [GroundCalibration](GroundCalibration.lean) verifies that the two-element case recovers ordinary satisfaction in the same small-graph model.

[GroundReflection](GroundReflection.lean) takes a countable elementary substructure containing the order parameters, including the unit. This substructure is the ground for the generic construction. The forcing assertions transfer because the relevant forcing formulas are first-order formulas with these parameters. [EvaluatedModel](EvaluatedModel.lean) takes the range of evaluation of the names in this ground. It is transitive. The truth lemma and preservation of ZFC apply to this range. The result holds for **every** generic over this reflected ground. A generic exists by its external countability.

[GroundInclusion](GroundInclusion.lean) identifies check names with the collapse of ground sets. [SplitTags](SplitTags.lean) assigns incompatible values to one new tag above the old support. [SplitCompletion](SplitCompletion.lean) carries this splitting to the small Boolean completion. The property reflects to the countable ground. If its generic filter were an old set, the conditions outside the filter would form a dense set in the ground, contradicting genericity. [ProperExtension](ProperExtension.lean) gives strict inclusion. Here “proper extension” means strict inclusion of the two transitive domains.

### Measures, covers and cardinals in the extension

The set of reals of the constructed model is countable from the outside. Its **internal** cardinality and its **internal** outer measure have to be evaluated with the functions and the open codes available in that model. The following interpretation makes this distinction explicit.

* [StandardWorld](StandardWorld.lean) uses the standard cut of YesMetaZFC. External well-foundedness implies that every member of the model's $\omega$ is a numeral. [StandardBits](StandardBits.lean) gives an injective reading of the internal reals in Cantor space. Every finite pattern occurs. [StandardWindows](StandardWindows.lean) and [StandardCells](StandardCells.lean) recover all clopens and their finite tests. [WorldUniqueness](WorldUniqueness.lean) shows that the underlying model determines the entire window interpretation.
* [FiniteRows](FiniteRows.lean) enforces only the first $n+1$ entries of the multiplication graph when testing a sum repeated $n$ times. This suffices to read the internal rational arithmetic in any standard world.
* [ModelProbabilities](ModelProbabilities.lean) proves that a valid table determines exactly one atomless Borel probability on the ordinary bit space. Conversely, a probability $\mu$ is available in $V$ when $V$ contains its rational comparison table. [NaturalTables](NaturalTables.lean) and [NaturalCodes](NaturalCodes.lean) remove the choice of rational carrier by using $(W,n,m,k)$ to test $\mu(W)\leq q$, where $n>0$ and $nq+m=k$. This is `V.hasMeasure μ`. The universal test quantifies over all mathlib measures with probability, atomlessness and this code in $V$.
* [CodedOpen](CodedOpen.lean) takes the infimum of $\mu(O)$ over open supersets of the trace with a code in $V$. [CantorOpenCompact](CantorOpenCompact.lean) shows that any internally coded union of clopens works. The library's internal finite-subcover theorem and standardness of finite sets ensure that containment of a clopen in such a union is absolute. In particular [OpenTraceMass](OpenTraceMass.lean) proves that the trace of the whole internal cube has outer mass one for any probability. This would fail with unrestricted external open covers in a countable model.
* [ModelAdditivity](ModelAdditivity.lean) reads the trace of an internal union as the actual union of the traces. Families and injections witnessing size bounds are internal. There is no Borel restriction on the members of a family. [ModelGap](ModelGap.lean) proves the equivalence with the closed sentence in both directions.

### Comparison with the base library

[StandardFinite](StandardFinite.lean) and [FiniteMassBound](FiniteMassBound.lean) turn internal injections of finite products into numerical bounds and back. At a deciding length $n$, [FiniteCubes](FiniteCubes.lean) identifies the accepted words with the image of the clopen under restriction to $n$ bits. By [HaarFiniteCount](HaarFiniteCount.lean), the mass is the number of these words times $2^{-n}$. Thus the library test that $2^k$ copies of the accepted words inject into the whole cube at this length says precisely that the Haar mass is at most $2^{-k}$.

[HaarLibraryNull](HaarLibraryNull.lean) passes to open covers, including the change from precision $k$ to $j+1$. [LibraryConclusion](LibraryConclusion.lean) then uses `CantorMass.union_iff` for unbounded families. The result `StandardWorld.library_add` identifies the lower minimum with `CantorMass.Add_d` in every standard world. The higher minimum uses all the measures specified above. The next section treats the separate chart-based presentation in [Main](Main.lean).

## Original measure definitions

[ProjectSentence](ProjectSentence.lean) uses the following closed sentence, with $P=\mathcal P(w)$.

$$
  \exists w,P,a,b\quad w=\omega\ \land\ P=\mathcal P(w)
  \ \land\ \mathrm{Add}_{\mathcal N}(a)
  \ \land\ \mathrm{Add}_{\mathcal{UN}}(b)
  \ \land\ a\in b.
$$

The actual predicates are `CantorMass.Add_d` and `MeasureAdd_d`. In [MeasureSeparation](MeasureSeparation.lean) the descriptions of a bad family, a cover and their minimum sizes now allow a model in any universe. The formulas are unchanged. The sentence `measureSeparation` in that file imposes additional cardinal equations. The closed sentence `projectGap` isolates just the strict comparison.

### From a clopen table to an internal Borel law

For an internal $X$, let $p(X)$ be the infimum of the external masses of open covers of its trace **coded in the model**. [OuterCost](OuterCost.lean) proves submodularity by taking the union and intersection of two nearly optimal open covers. [RationalPrices](RationalPrices.lean) detects $p(X)<q$ internally using a single open row with a rational bound strictly below $q$.

The passage to a countable union must take place inside the model. [OpenSelection](OpenSelection.lean) uses the internal index injection, a shift of the dyadic budgets and uniformization to choose **one coded family** of open supersets, with total excess as small as desired. By submodularity, replacing one set by its open superset increases any finite union's cost by at most that set's excess. [FiniteOpenCost](FiniteOpenCost.lean) sums the errors. [InternalContinuity](InternalContinuity.lean) passes to the directed union of the finite open unions. In particular, a common upper bound on an internally countable directed family passes to its union.

Call a subset balanced if the costs of the set and its complement relative to the internal cube sum to at most one. Submodularity and normalization imply the exact splitting identity for this subset. [BalancedClass](BalancedClass.lean) defines the class by rational tests and constructs it as an internal set. It contains clopens, is closed under relative complements, and is closed under internal countable unions by the finite-union estimate. Every internal open set is the directed union of the clopens below it by [OpenBasis](OpenBasis.lean). Thus [BorelPrice](BorelPrice.lean) applies to every internal Borel set.

[ReadUnitReal](ReadUnitReal.lean) and [ReadRealSum](ReadRealSum.lean) interpret the library's unit-interval codes, including order and addition. [PriceGraph](PriceGraph.lean) constructs a single internal graph of values. Its mesh entry at $n$ is $\lfloor n p(X)\rfloor$. [WriteBorelLaw](WriteBorelLaw.lean) proves that the graph satisfies the original law predicate. The proof uses normalization, diffuseness, additivity for differences and continuity from below.

### From every internal law back to a probability

[ReadBorelLaw](ReadBorelLaw.lean) restricts an arbitrary internal law to clopens and extends its content to a mathlib Borel probability $\mu$. [LawRestriction](LawRestriction.lean) recovers the internal rational comparisons including equality at a cut. The original law is bounded by $p$ on open sets by directed continuity, and hence on Borel sets by approximation. Applied to the complement, that bound gives the opposite inequality by normalization. This proves agreement on **all internal Borel sets** in [LawAgreement](LawAgreement.lean).

Absence of atoms on the trace alone would not prove that $\mu$ has no atoms. For each precision, [LawDiffuse](LawDiffuse.lean) collects all clopens satisfying the budget. Their union contains all the model's reals by the singleton case. Internal compactness yields a finite subcover, hence the union covers the whole external cube. Every point therefore has arbitrarily small neighbourhoods. The theorems `Ruler.unique_borel_law` and `Ruler.law_equivalence` give uniqueness and the exact range of this interpretation.

[CodedHulls](CodedHulls.lean) and [BorelHulls](BorelHulls.lean) turn separate precision tests into a single coded null $G_\delta$ hull for each measure. For **every** internal set $X$, [ProjectLaws](ProjectLaws.lean) now identifies `Laws.OuterZero_d` with the test in `StandardWorld.nullForAll` restricted to subsets of the internal cube. The witness may depend on the law. The original [all-probabilities theorem](AllProbabilities.lean) also identifies this with the injection test.

### Back to the completion

[ReflectionTest](ReflectionTest.lean) gives both directions of the truth test. If the value of a sentence is below one, its Boolean complement is a positive condition. Reflect this particular condition along with the algebra, and take a generic through it. The extension satisfies the negation. Therefore truth in **every** such extension proves value one. [ProjectConclusion](ProjectConclusion.lean) applies this criterion to the same completion used for `cardinalGap`. Independently, [ProjectCalibration](ProjectCalibration.lean) identifies the two-valued reading of `projectGap` with `additivity haarIdeal < additivity universalIdeal`.

### Cardinal bounds

Let $\kappa$ and $\delta$ be the first two uncountable cardinals of the extension. [SmallFamilies](SmallFamilies.lean) uses countable closure of Haar nullity and the family of singletons. [InternalBounds](InternalBounds.lean) gives

$$
  \kappa \le a < b \le \operatorname{non}(\mathcal N), \qquad \delta \le b.
$$

This proves closure of universal nullity under every family of size at most $\kappa$ in that extension.

A separate result assumes CH in the ground. [LabelRows](LabelRows.lean) assigns a countable list to each old label, covering every pair in at least one direction. The bounded formulas for coverage and uniqueness hold also for mixed names. [LabelSize](LabelSize.lean) proves that such a family has size at most $\kappa$. Indeed, if it has at least $\kappa$ elements, select $\kappa$ of them. Any point outside the union of their lists must list all the selected points, an impossibility. [FirstMinimum](FirstMinimum.lean) applies this to the index of the ordinary counterexample, proving $a=\kappa$. [FirstConclusion](FirstConclusion.lean) records this consequence separately. The unconditional strict comparison uses no CH hypothesis.

## The forcing argument

The main finite-input and preservation results corresponding to §§5, 6 and 8 of the Chinese manuscript enter the proof through the following constructions.

1. [GroveSampling](GroveSampling.lean) realizes the diagonal action over an arbitrary complete prefix embedding. [ObservationDensity](ObservationDensity.lean) gives density for fixed joint events. [GroveFrame](GroveFrame.lean) places all finite input sets and coordinate injections in the same diagram.
2. [GroveProbability](GroveProbability.lean) constructs strictly positive relative probabilities using a countable mixture of finite grids. [DataBoth](DataBoth.lean) and [GroveData](GroveData.lean) supply both quotient probabilities for the activated product. Strictness uses support equal to the projection. Only finite additivity is used for the charges.
3. [EndpointSquares](EndpointSquares.lean), [InsertionPath](InsertionPath.lean), [ProductSamplerData](ProductSamplerData.lean) and [ChainSamplerData](ChainSamplerData.lean) transport the specified states through the insertion maps. The identities concern arbitrary events of the completed algebras. [FullInsertion](FullInsertion.lean) and [PlacedInsertion](PlacedInsertion.lean) put the two arrows in one diagram, with agreement of top maps.
4. [PreparationOrder](PreparationOrder.lean) uses diagrams on small supports with surjective tags. An extension includes a compatible diagram map and transports all old tags. Surjectivity ensures uniqueness on the top algebra. The forcing used here omits the separate guards of the manuscript's uniformity calculation.
5. [JointOrder](JointOrder.lean) uses pairs of a preparation condition and a nonzero element of its top algebra. The target algebra is the regular-open completion of this one order. Densely, at most continuum many Boolean values can be read in one local algebra by [PreparationStable](PreparationStable.lean) and [JointReading](JointReading.lean). This applies to codes for covers, masses, compact trees and reals. Arbitrary subsets of reals are handled via their Boolean membership functions.

### Universal closure

Fix a condition and an arbitrary valid law name. Choose a null hull for each of the input sets under this law. If the union cannot be covered, [LimsupHull](LimsupHull.lean) and [UnboundedWitness](UnboundedWitness.lean) give witnesses to escape from the listed tests arbitrarily high in the preparation. The witnesses come with countable subfamilies. The case of a name that is new only on part of a condition is handled by mixing in a fresh real on the complementary part.

[TemplateSpace](TemplateSpace.lean) takes a successor order large enough to code all the local templates. [Cohort](Cohort.lean) and [ExhibitLink](ExhibitLink.lean) obtain a stationary family with the same prefix, table, marked real and countable subfamily. Equal tables induce the required isomorphisms, including the specified states and common tags. [PetalInsertion](PetalInsertion.lean) realizes a compatible copy after any further extension.

The order of quantifiers in [CaptureCriterion](CaptureCriterion.lean) is essential. First fix a single countable subfamily and a single atomless sampler. Then every further preparation extension, every positive local condition and every compact tree name of positive sampler measure admit a further strengthening hitting the tree with a member of this subunion. The sampler may differ from the initial law.

By [EncodedUnions](EncodedUnions.lean) the sampler has a valid rational comparison table in the final completion. Hence each set of the countable subfamily has a null hull for this same sampler. Read the hulls simultaneously on a later condition. [CaptureObstruction](CaptureObstruction.lean) deletes one open layer per hull with total cost at most $1/2$. The compact remainder has positive measure and excludes the entire selected subunion. This contradicts capture. It follows that the original union is null for the arbitrary law initially chosen.

### Ordinary failure

The ground labels enumerate sequences of small clopens, replacing inadmissible entries by empty ones. The limsup for each fixed sequence is null by a summable tail bound. If a common null hull existed below a positive condition, it could be read on one small charged algebra. [IndependentWindows](IndependentWindows.lean) gives independent coordinate blocks. [FiniteIncidence](FiniteIncidence.lean) bounds finite sums of charges for the exceptional events, using a uniform bound on their pointwise multiplicity. [ThinWindow](ThinWindow.lean) and [DenseWindows](DenseWindows.lean) select a sequence for which every positive remaining clopen piece can be hit again at arbitrarily late stages. [WindowPath](WindowPath.lean) reads a real following these hits and escaping the proposed hull. [OrdinaryUnion](OrdinaryUnion.lean) transfers the contradiction to the original condition.

### Least cardinals

[InternalFamilies](InternalFamilies.lean) forms each ideal by separation from the entire internal power set of the Cantor space. It forms the range of the ordinary witness by replacement. [SingletonCovers](SingletonCovers.lean) proves that singletons are universally null using arbitrarily narrow prefix cells. The ordinary positive union thus also gives a bad family of singletons for the universal ideal. Both minimum cardinals exist by the library's least-size theorem.

For the strict lower bound, [ScatterFamily](ScatterFamily.lean) takes any internal injection of a family into $I$ and puts each member in its indicated fiber, with empty fibers elsewhere. The internal total set is exactly the original union. The universal closure statement rules out every such bad family. Thus the minimum for the universal ideal exceeds the first minimum.

## Logical strength and reuse

The closed sentence `cardinalGap` belongs to the repository's original first-order set-theory language. [InternalAdditivity](InternalAdditivity.lean) gives `Derives ZFC cardinalReduction` for the final elementary implication. The construction of the algebra, its Boolean value calculation, the quotient model and the syntactic consistency conclusion use Lean and mathlib as the metatheory. In particular [Boolean.ZFC](../../../InfinitaryCombinatorics/Forcing/Boolean/ZFC.lean) supplies value one for the ZFC axioms. No assertion that ZFC proves its own consistency follows.

[GroundSentences](GroundSentences.lean) defines the closed sentence `gapWitness` asserting that one order with a positive condition forces both conclusions at every positive condition. Theorems `ground_witness` and `ReflectedGround.witness` verify this sentence in the graph model and its indicated elementary substructures. [GenericConclusion](GenericConclusion.lean) gives `Consistent combinedTheory` in Lean, where the combined theory contains ZFC and both closed conclusions.

[WitnessReduction](WitnessReduction.lean) separately shows that consistency of ZFC with `gapWitness` implies consistency of the combined theory. For this reduction the input ground may be externally ill-founded and nonstandard. The statement `witness_derivation_iff` identifies exactly what a derivation of `gapWitness` in the original ZFC calculus would require on arbitrary countable grounds. The proofs about the graph ground and its elementary substructures alone do not give this derivation.

### Finite inputs and the size of the forcing

[PinSet](PinSet.lean) gives a small family containing a singleton and the finite ordinals and closed under the actual disjoint sums used in the proof. Every finite set and every injection of finite sets have representatives. The analytic results about individual finite tuples continue to use arbitrary finite types. At the level of an entire diagram, the families of algebras and states in `SamplerFrame`, `SamplerData` and `CutMark` now use `[PinSet F]` in place of `[Fintype F]`. A construction starting on all finite types can be restricted along the parent instance. To ask about a particular finite set outside the system, choose a bijection with its finite ordinal and carry its injections along that bijection. No uniqueness of chosen states across equinumerous types is used. [SmallTables](SmallTables.lean) retains the specified probabilities separately for every input and every injection.

Label every element of each small local algebra by a ground real. A diagram table records the order, maps, actions, tests and states, using the Boolean values of rational comparisons of the states. [ChargeThresholds](ChargeThresholds.lean) proves that these determine the required residual equalities. The tables form a set before choosing the large stationary index order. Afterwards the supports, tag domains and tag values also have set-sized codes. Include the label of the particular nonzero element of the top algebra in a condition code.

In ZFC, use the relation “some labelling of $x$ produces $r$” for one fixed diagram at a time. The set of possible $r$ for $x$ is a nonempty subset of the small alphabet. A single selector on **nonempty subsets of the alphabet** suffices. This fixes a record for every presentation by a formula with set parameters. It never asks for a simultaneous labelling of arbitrarily large collections of carriers.

By separation form the set $C$ of records attained. For each attained record take the least rank at which it has a presentation. Replacement bounds these ranks, and choice can select one full presentation per record. The record need only determine comparison. For example it retains the pointwise values of the chosen states, without coding the integral operator on arbitrary arguments. [EqualMark](EqualMark.lean) and [DiagramColours](DiagramColours.lean) give the required arrows from matching tables. Matching tags and the nonzero element give mutual extension. Thus one can also define the order on $C$ by the existence of comparable representatives. Every pair of representatives then has the same comparison.

Compute regular opens directly on $C$. Write $c(x)$ for the selected record. Interpret a test on an arbitrary diagram condition $x$ by the regularized cone below $c(x)$. If $b\le c(x)$, every representative of $b$ lies below $x$. Conversely every refinement of $x$ maps to such a $b$. Consequently the density test for a join has the same meaning using arbitrary diagram conditions as it does using only codes. For a fixed definable family indexed by a class of presentations, take its range by separation in the set $\mathrm{RO}(C)$ and then take the join there. There is no power set of a proper class in this argument.

One more use of choice occurs in [HistoryChoice](HistoryChoice.lean). Fix the requirement at each stage and its parameters. Starting at the given initial diagram, recursively bound the candidate histories at stage $i$ by a set $H_i$. The coherent prefixes are a subset of $\prod_{j<i} H_j$. For each such prefix, the extension lemma supplies a continuation, including all diagram maps and the limit cone when required. Collect **all** continuations at the least rank that works for that prefix. Replacement and union give $H_i$. This definition of the levels by recursion involves no choices. Well-order the union of the levels and recursively take the first continuation of the prefix actually constructed. This handles the stabilization argument even when its collection of hypothetical diagrams was initially unbounded in rank. The top map for any comparison is already unique by [PreparationOrder](PreparationOrder.lean).

Apply the set-forcing theorem to this presentation. Truth in the hierarchy of names can be read one fixed formula at a time. For an existential quantifier the attained Boolean values form a subset of the algebra by separation. Below their supremum, choose a maximal antichain of refinements with witnessing names. Least ranks bound a set of candidates per piece, and mixing gives one name. This argument calls for neither a set of all names nor a ground enumeration of all measures of the extension. The relative consistency argument translates any putative finite proof of a contradiction using these formula instances.

The Lean implementation first sizes the tables in [SmallOrder](SmallOrder.lean). [ConditionCode](ConditionCode.lean) and [CodedConditions](CodedConditions.lean) use the range of the records and prove preservation and reflection of the preorder. [CodedCones](CodedCones.lean) verifies the cone and density tests on this small set of conditions. [CodedCompletion](CodedCompletion.lean) transports lower sets and takes double pseudocomplements. [RenameNull](RenameNull.lean) pulls an arbitrary target law back to the source and transports the cover of each precision forward. The theorem `set_forces_both` in [SetConclusion](SetConclusion.lean) exhibits a preorder in `Type 0` and Boolean value one on its regular-open completion. Its names live in the next universe.

This gives a set-sized presentation in Lean. Formalizing the entire construction in arbitrary first-order models of ZFC, or deriving in ZFC the existence of the forcing witness, is outside this metatheorem. It does not on its own certify a proof reduction in a weaker proof-theoretic metatheory. See [Forcing](Forcing.lean) and [Ground](Ground.lean) for the separate object-language route to the more detailed spectrum.
