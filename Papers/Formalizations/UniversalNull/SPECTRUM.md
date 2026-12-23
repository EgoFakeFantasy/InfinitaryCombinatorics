# The three successor cardinals for the first coordinate

For all seven values without the arithmetic assumptions below, see the [product proof](PRODUCT.md). It uses this forcing as the first coordinate.

[ProjectConclusion](ProjectConclusion.lean) proves strict separation without hypotheses on ground cardinal arithmetic. The calculation here uses the same forcing. The letters in the next table stand for the values **in the extension**. The hypotheses in the left column refer to the ambient Lean universe used to build the forcing.

| Ground assumptions | Conclusion | Lean theorem |
| --- | --- | --- |
| None | $\aleph_1\le\mathrm{add}(\mathcal N)<\mathrm{add}(\mathcal{UN})\le\mathrm{non}(\mathcal N)$, $\mathrm{cov}(\mathcal{UN})=\mathfrak c\ge\aleph_3$ | [high_extension](HighExtension.lean) |
| $\mathfrak c_0=\aleph_1$ | In addition, $\mathrm{add}(\mathcal N)=\aleph_1$ and $\mathrm{add}(\mathcal{UN})=\mathrm{non}(\mathcal N)=\aleph_2$ | [second_extension](SecondMinimum.lean) |
| $\mathfrak c_0=\aleph_1$ and $2^{\mathfrak c_0}=\mathfrak c_0^+$ | In addition, $\mathrm{cov}(\mathcal{UN})=\mathrm{cof}(\mathcal N)=\mathfrak d=\mathfrak c=\aleph_3$ | [paper_extension](PaperExtension.lean) |

Here $\mathfrak c_0$ denotes the ambient continuum. The construction does not use the generalized continuum hypothesis at larger cardinals. The assumptions of the last two rows occur as explicit arguments of the Lean theorems.

## Index sets and sizes

Use $I$ for the set of ground real labels, $K$ for a set of size $2^{\mathfrak c_0}$, and $\Omega$ for the initial ordinal of the successor of that size. A fourth set $D$ of size $\mathfrak c_0^+$ indexes the random real names. First count these sets outside the forcing. In the Boolean model, compare the interpretations of their names by actual injections.

1. [ChargeThresholds](ChargeThresholds.lean) associates to a readable charge and each rational threshold the Boolean value of having value below that threshold. These Boolean values determine the charge up to residual equality for each argument. This is the equality required in [StateCoherence](StateCoherence.lean). Strict positivity and normalization hold for the original charge names. They bound each value by one, so passage to real values loses no information.
2. [StateColours](StateColours.lean) uses those tests in the state tables. The previous encoding stored a value at each Stone point. The new comparison uses the two strict state names in [EqualMark](EqualMark.lean). Equality of table entries gives equality after pullback on a residual set, which suffices for all the required commutative squares. No pointwise equality on exceptional sets is asserted.
3. [TableCapacity](TableCapacity.lean) and [TableEstimate](TableEstimate.lean) code the tables by subsets of $I$. Finite input objects use the shapes in [PinSet](PinSet.lean). Every injection still has its own entry. Thus [SmallOrder](SmallOrder.lean) can use $\mathfrak c_0$ as the exponent in the size of $K$.
4. [ShortJoin](ShortJoin.lean) stabilizes the join of the inner approximations of a family of events. On a stronger preparation this gives a countable subjoin with the same local value. The argument uses the charge of the local top. It makes no chain condition assumption on the entire preparation. [NoListing](NoListing.lean) applies this to each row of a putative listing of $K$ by $I$. At most $\mathfrak c_0$ ground indices can occur in the resulting rows. An omitted index contradicts surjectivity.
5. [TagValues](TagValues.lean) reads each real locally by a sequence of tags in $\Omega$. [TagLists](TagLists.lean) and [PairTable](PairTable.lean) list pairs of such sequences in one direction using $K$ entries at each sequence. [TagEnumeration](TagEnumeration.lean) and [LabelSize](LabelSize.lean) turn this into an internal size bound. In particular the continuum in the extension is at most the Hartogs number of the interpretation of $K$.

## Lower bound on the size of a cover

Suppose a family indexed by $K$ covers every real by universal nulls. Use the ordinary null family from [OrdinaryUnion](OrdinaryUnion.lean) and fix a positive Boolean condition where its union escapes every single test. [HighMember](HighMember.lean) finds, above any requested ordinal, a member of that union still escaping the lower algebra. A countable part of the proposed cover contains the selected name locally.

[WideCover](WideCover.lean) fixes the set of selected indices on a stationary subfamily. The fixed indices can be enumerated using $I$. The existing capture argument now applies to a family indexed by $I$, with a countable part captured by a diffuse test, contradicting universal nullity. The same proof shows that a union of ordinary nulls indexed by $I$ is null whenever a union of universal nulls indexed by $K$ covers it. [SmallIntersection](SmallIntersection.lean) allows an arbitrary subset of the ordinary union, and [BoundCodes](BoundCodes.lean) treats the case of singletons.

[CoverNames](CoverNames.lean) and [CoverData](CoverData.lean) handle arbitrary internal covers. The excluded size bound, the singleton cover, and the upper bound on the size of the real line give [HighCardinal](HighCardinal.lean). The strict lower bounds on the two index sets give the three distinct uncountable cardinal levels.

## Upper bound on uniformity

A single injection $D\times\omega\to\Omega$ fixes the rows of the array before any null hull is named. Each preparation uses at most $\mathfrak c_0$ tags, so an entire row is unused. After reading a proposed hull on a small top, apply the simultaneous random extension of [RandomExt](RandomExt.lean). The same random bits belong to the lower algebra at every old main mark by [InputWords](InputWords.lean). Thus they can be recorded in the free row without destroying any old cut. [GuardAvoids](GuardAvoids.lean) checks avoidance of the old hull by the residual and almost-everywhere interpretation of the product. [GuardTags](GuardTags.lean) realizes the assignment. This argument works below every positive condition, so the fixed array is Haar positive.

[GuardLists](GuardLists.lean) compares the size of $D$ to $I$ inside the model. Under ground CH the array has size at most $\aleph_2$. The previously established inequalities give equality for uniformity and universal additivity. The second arithmetic hypothesis gives the matching upper bound $\aleph_3$ on the continuum via [HeightWindow](HeightWindow.lean).

## Eventual domination and cofinality

[Growth](Growth.lean) proves that any name for an eventual upper bound of the cut digits remains fresh from the lower algebra. The proof projects a hypothetical agreement onto the lower algebra and uses unboundedness above every finite stage. [CountableSelection](CountableSelection.lean) now accepts either the original escape test or this growth test as a certificate of freshness. Both are preserved by the maps and relabellings used in the stationary family.

[BoundReading](BoundReading.lean) mixes a dominating candidate locally and selects a countable part of the family of singleton sets. [NoDominating](NoDominating.lean) uses the same stationary argument as for covers. [DominatingValues](DominatingValues.lean) makes one name escaping every member of the proposed family. [LowerDom](LowerDom.lean) uses the library's small-cover and Boolean domination results for internal families, including families with no fixed ground enumeration. [DomComparison](DomComparison.lean) verifies the size comparison needed by [large_cofinality](Calculation.lean).

## Statements and logical strength

[PaperSpectrum](PaperSpectrum.lean) proves that the original closed sentence `measureSeparation` has Boolean value one. [PaperExtension](PaperExtension.lean) proves this as well for the chart version `separation` and places the two sentences, the strict comparison and the explicit measure test in one well-founded generic extension. The outer zero condition uses every atomless Borel probability represented there. In particular its use for an arbitrary subset makes no measurability assumption about that subset.

The seven cardinal values are the numerical assertion of the [English manuscript](Manuscript/separation-en.tex). The proof here goes directly through the obstruction to a small cover. It does not claim the separate full-outer-measure subset conclusion (L) of the manuscript. The meaning of consistency is the one in the [logical strength discussion](MATHLIB_SEPARATION.md#logical-strength-and-reuse). The product proof removes the arithmetic parameters in Lean. Deriving the forcing witness inside first-order ZFC remains a separate task.
