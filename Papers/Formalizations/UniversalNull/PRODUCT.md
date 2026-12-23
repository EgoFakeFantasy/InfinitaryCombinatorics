# The three successor cardinals without ground arithmetic assumptions

The theorem [full_spectrum_extension](SpectrumExtension.lean) uses a single generic filter. In the resulting proper, well-founded extension of a countable ground it gives

$$
\operatorname{add}(\mathcal N)=\aleph_1
<\operatorname{add}(\mathcal{UN})=\operatorname{non}(\mathcal N)=\aleph_2
<\operatorname{cov}(\mathcal{UN})=\operatorname{cof}(\mathcal N)
=\mathfrak d=\mathfrak c=\aleph_3 .
$$

All seven values refer to the cardinals of the extension. Neither CH nor a value of $2^{\aleph_1}$ is an argument. The theorem also specifies a family of at most $\aleph_1$ Haar null sets with positive outer union. It quantifies separately over **every** family of at most $\aleph_1$ universally null sets and **every** atomless Borel probability in that extension.

## Guide to the statements

| Lean declaration | Conclusion |
| --- | --- |
| [spectrum_forcing](SpectrumProduct.lean) | A preorder in `Type 0` with nontrivial Boolean completion where all six closed statements have value one. |
| [ReflectedGround.product_theory](SpectrumProduct.lean) | Every generic over the reflected ground gives the combined theory in the range of valuation. |
| [ReflectedGround.name_evaluation](GenericComparison.lean) | Each name class has its actual value. This gives a membership isomorphism onto the transitive range. |
| [full_spectrum_extension](SpectrumExtension.lean) | The same extension with explicit witnesses for the seven minima and cardinalities, both definitions of universal nullity and the two union tests. |
| [full_spectrum_consistency](SpectrumExtension.lean) | Consistency of ZFC with the four sentences in `spectrumTheory` together. |
| [relative_to_spectrum_anchor](SpectrumCertificate.lean) | A separate reduction using the consistency of ZFC with an explicit ground witness. It also works with externally ill-founded countable models. |

The shorter proof of strict separation alone starts at [ProjectConclusion](ProjectConclusion.lean). For the fixed first coordinate and its combinatorics see the [forcing argument](MATHLIB_SEPARATION.md) and [the calculation for that coordinate](SPECTRUM.md).

## A single product

Use $c_0=2^{\aleph_0}$ in the ambient universe. Fix four sets of labels there.

| Set | Size | Role |
| --- | --- | --- |
| $I=\mathcal P(\omega)$ | $c_0$ | Index the ordinary null family and the closure test. |
| $A$ | $\aleph_1$ | List each initial segment using natural numbers. |
| $D$ | $c_0^+$ | Index the Haar positive array. |
| $K$ | $2^{c_0}$ | Bound the sizes of putative covers and dominating families. |

Let $P$ be the set presentation of the preparation and its final forcing. In [ClosedMatchings](ClosedMatchings.lean) let $S$ consist of partial injections from $K$ to $D$ of size at most $c_0$. Let $R$ consist of countable partial injections from $I$ to $A$. Extension is strengthening. The union of any decreasing chain of conditions of length at most $c_0$ in $S$, or at most $\aleph_0$ in $R$, is a lower bound. A graph can be enumerated with one extra symbol for unused entries. Thus $|S|\le |K|$ and $|R|\le c_0$ by $|K|^{c_0}=|K|$ and $c_0^{\aleph_0}=c_0$.

Take the regular-open completion of $P\times S\times R$. Both side orders are chosen before forcing. We will need the two chain bounds in the ambient universe only. An argument using closure inside an intermediate extension would require an additional preservation theorem.

Write $B=\operatorname{RO}(P)$, $C=\operatorname{RO}(P\times S\times R)$ and $j:B\to C$ for the complete embedding. Use $[a,t,r]$ for the meet of $j(a)$ with the event given by the side conditions $t,r$. Rectangles with $a\ne0$ are positive and dense. They can be refined below a prescribed rectangle by strengthening all three coordinates. For $x\in C$ let

$$
 L_{t,r}(x)=\bigvee\{a\in B:[a,t,r]\le x\}.
$$

By [ProductSections](ProductSections.lean), $a\le L_{t,r}(x)$ iff $[a,t,r]\le x$. This section grows as either side coordinate is strengthened. A *reading* of $x$ by $b$ on a rectangle means that $x$ and $j(b)$ have equal intersections with the rectangle.

## Simultaneous reading

The key fact in [SimultaneousReading](SimultaneousReading.lean) has a particular order of quantifiers. Given at most $c_0$ rows $(x_{i,n})$ with countably many columns, $a\ne0$ in $B$ and $t\in S$, there are $0<b\le a$ and $u\le t$ such that

$$
 \forall i\ \forall r\in R\ \exists l\le r\ \exists (z_n)\in B^\omega\
 \forall n\quad [b,u,l]\wedge x_{i,n}=[b,u,l]\wedge j(z_n).
$$

One old condition and one large side condition work for **all** rows. The small side condition may depend on the row and on the starting point in $R$.

1. [SideStabilization](SideStabilization.lean) carries the $S$ coordinate through the preparation strategy. At a limit, use the existing smooth history extension for the preparation and a lower bound in $S$. This also allows a demand involving both coordinates at each successor.
2. For fixed $x,r$ use the inner approximation of $L_{t,r}(x)$ in the current preparation. Under refinement the old approximation maps below the new one. If strict increase were always possible, perform $c_0$ increases and map all corresponding intervals to the common last algebra. The local strictly positive finite charge excludes these disjoint nonzero intervals. Stabilize simultaneously for all entries and all $r$, at most $c_0$ demands.
3. On this common preparation, the stabilized sections of any one entry form a monotone family in a charged algebra as $r$ strengthens. Decide all rational comparisons with its charge by countable closure. Further refinements have the same charge, hence the same value by strict positivity. Density of rectangles now gives an exact reading. Countable closure handles all columns of the row.

Consequently every real name for the product is locally an old real name. This assertion refers to the first forcing coordinate. A family of sets of reals can still be new.

## New families and new measures

The ordinary algebra already satisfies a useful implication from [WideCover](WideCover.lean). For a given atomless law, if the union of $I$ many null sets for that law is covered by $K$ many universally null sets, then the union is null for the law. The argument permits the two covers to have different indices. This is the form needed after adding $S$ and $R$.

Fix any valid product name $T$ for an atomless probability. The clopen comparison table uses just countably many bits. Read it on a smaller rectangle. In [ProductMeasures](ProductMeasures.lean), validity descends along the rectangle by the Boolean interpretation of the probability test. A patch off its support gives a globally valid old law $A$ agreeing with $T$ there. Conversely, any valid old law lifts to a valid product law. Residual validity is sufficient. There is no assertion of pointwise validity at arbitrary ultrafilters.

For a product name $X$ for a subset of Cantor space, its old section at $(t,r)$ has membership value $L_{t,r}(X(jw))$ at an old name $w$. The following three steps prove `Boxes.Uniform.covered` in [ProductEnvelopes](ProductEnvelopes.lean).

1. Every section of a universally null set is universally null on the old support. For any old atomless law lift its table and read the new null hull locally. Descend the clopen levels and their bounds. The density argument gives nullity on the full support.
2. Suppose $X_i$ is $T$-null for each $i\in I$. Apply simultaneous reading to the levels of their open covers, one countable row per $i$. This fixes a nonzero old support $b$ and a condition $u$ of $S$. For each $i$ and each permitted small condition $r$, the envelope
   $$
      E_{i,r}=\bigcup_{v\le u}\operatorname{section}_{v,r}(X_i)
   $$
   is $A$-null on $b$. Indeed, strengthen $r$ to read the row. Membership in any of the indicated sections persists under this strengthening, so one old row covers the entire envelope.
3. Suppose also that the product union is covered by universally null sets $Y_k$, with at most $|K|$ indices. The union of the envelopes is covered by the old sections of the $Y_k$ over the refinements of **both** side coordinates. If the existential choice of $k$ needs a refinement, take that refinement before passing to the old section. The proof of `Boxes.below_join` uses density of rectangles at exactly this point. A right adjoint need not preserve arbitrary joins.

There are at most $c_0$ envelopes and at most $|K|$ covering sections. Apply the old implication to $A$ and these two collections. Lift the resulting null hull. If a new real escaped it on a positive condition, a local old reading of that real would contradict the bound for the old sections. The argument works below every proposed countercondition. Taking $Y_i=X_i$ proves closure for a universally null family. Taking the $Y_k$ to be singletons proves the small-subset assertion for Haar measure.

[SmallTraceWindow](SmallTraceWindow.lean) verifies the corresponding statement for intersections of two unions in the Boolean model. Both row hypotheses are imposed only on their joint truth value. [SmallTrace](SmallTrace.lean) uses internal injections to index an arbitrary family and a family of singletons. Empty fibers are allowed. Thus for **every** $Z$ in the extension,

$$
 |Z|\le\aleph_2,\qquad Z\subseteq\bigcup_{\xi<\aleph_1}H_\xi,\qquad
 H_\xi\in\mathcal N\quad\Longrightarrow\quad Z\in\mathcal N .
$$

This is (S) in the manuscript. The numerical theorem uses the cover obstruction directly. The stronger full-outer-measure subset assertion (L) is a separate statement.

## Preserve the other bounds

[ProductPreservation](ProductPreservation.lean) lifts the family of Haar null hulls and the positive array. A product null hull covering either witness on a positive rectangle would give an old null hull on a nonzero old support. Every product real is locally an old name, so the old enumeration by tag sequences still works.

For the lower bound on the covering number, take all sections of each member of a proposed $K$-indexed cover. The old obstruction applies because $|K\times S\times R|\le |K|$. For domination take the coordinatewise lower sections of each proposed function code. On a rectangle where the function has a reading, those sections agree with the reading on the old support. Thus a dominating family of the indicated size would already dominate all old functions with that same bound on its size.

## Calculate the internal sizes

A fresh value is available for every label in either matching order. The generic injections transport lists for $A$ and $D$ to lists for $I$ and $K$, respectively. The lists cover each pair in at least one direction. A row may have unused entries. In [WeightedEnumeration](WeightedEnumeration.lean) the weight for entry $(i,n,j)$ is
$$
  \bigvee_a\left(\lVert e(i)=a\rVert\wedge\lVert e(j)=g(a,n)\rVert\right),
$$
where $e$ is the injection and $g$ the old list. Distinct outputs have disjoint weights. Coverage is proved as a statement with existential quantification over names, including mixed indices.

* The lifted ordinary family has positive union, so $I$ is uncountable in the extension. The countable pair lists give $|I|\le\aleph_1$. Countable additivity gives the matching lower bound for Haar additivity.
* A listing of $K$ by $I$ would cover the positive array by $I$ many singletons, contrary to the universal closure theorem. The second lists give $|K|\le\aleph_2$, so $|K|=\aleph_2$. The array is indexed by $D$, which embeds into $K$. Its positivity and universal closure give the common second level.
* The enumeration by tags gives $\mathfrak c\le |K|^+$ internally. The absence of a $K$-indexed universal cover gives the reverse bound. The domination obstruction and the library inequalities for Haar cofinality give the remaining two values.

## Logical scope and verification

[GenericComparison](GenericComparison.lean) compares the quotient of the names and their evaluated values by the two atomic truth lemmas for the **same** generic. This permits the use of `Boolean.DomAt_d` at its original universe level. The internal cardinal of the Cantor space is unique, so the domination and cofinality witnesses refer to the third Hartogs number already used for the covering number.

`V.hasMeasure μ` means that **the final model** contains the rational clopen table of $\mu$. The theorem states its equivalence, for atomless probabilities, with representation by an internal Borel law. Each such law determines a unique Borel probability. The outer measure in the theorem is the infimum over open covers coded in the extension. The externally countable trace would have zero outer measure if arbitrary external covers were allowed.

The unconditional consistency theorem is in Lean's metatheory. The separate sentence `spectrumAnchor` asserts that one nonempty forcing forces the four sentences used in the combined theory. [SpectrumCertificate](SpectrumCertificate.lean) verifies it in the small-graph universe and in the reflected ground. Its reduction from a ground satisfying the sentence works without external well-foundedness. A derivation `Derives ZFC spectrumAnchor` would additionally require validity in all countable ZFC models, as made precise by `spectrum_anchor_iff`. The present Lean development does not provide that derivation.

For a targeted build from the repository root run

```powershell
lake build Formalizations.UniversalNull.SpectrumExtension
```

The expanded statements are in [CheckFormalizations](../../../CheckFormalizations.lean). The registered declarations and transitive axiom checks are in [Audit](../../../Audit.lean).
