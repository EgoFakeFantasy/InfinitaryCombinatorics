# Meeting MAD — native positive transfer and separate boundary results

Pinned upstream: InfinitaryCombinatorics #644 merge
`5f1c69f44a5ff3585319354e6fc090ec63c01f9e`, Lean 4.37.1.

`Formalizations.MeetingMADSeries.Positive` proves:

* `one_mad_all_square_cone_of_no_inner_measurable`: under native
  `¬ HasInnerMeasurable`, ONE ordinary infinite MAD family resists
  every source Katetov-below the square ideal.
* `one_mad_all_named_and_covered_of_no_inner_measurable`: the same
  family simultaneously resists EDfin, every finite block clique
  ideal, bounded-clique and finite-chromatic graph ideals, Solecki's
  ideal, every fixed regular-tree matrix ideal and its diagonal version.
* `inner_measurable_of_no_MAD_below_square`: failure of a resistant MAD
  for any actual source in that downward cone implies the native
  measurable-inner-model predicate.
* `inner_measurable_of_no_grammar_MAD` and named corollaries.

The square-source theorem is a finished native theorem, not a theorem
with an unsupplied ordinal, reader-calendar, or weak-square premise.
The exact deterministic complete-prefix grammar has the square as a
Katetov maximum by a checked actual map on physical tagged carriers.
The numerical reserve law follows from finite-union closure on proper
carriers; the source remains within the precise complete-prefix grammar.
The theorem does not assert that every F_sigma ideal is covered.

`katetov_square_iff_actual_hull` is an exact same-domain F_sigma hull characterization of this Katetov down-cone, for ideals containing the finite sets. `receiver_of_square_uniform` transfers all actual meeting receiver hypotheses, using the same chronological tests, rather than only transferring a final existence result. The deterministic grammar is hereditarily square-dominated with actual finite-pullback maps, has P+, and is tall exactly when there is an essential coordinate (under properness and finite physical rows). `Formalizations.MeetingMADSeries.Hull` composes the actual hull criterion directly into the same measurable lower-bound theorem.

## Verification

The core local root `Formalizations.MeetingMAD` was built with
`lake build` (6927 jobs) on the pinned 4.37.1 toolchain. The actual global
calendar and immutable recursion, native Dodd–Jensen/weak-square bridge,
named reductions and boundary modules were separately kernel replayed
against the same pinned dependencies. The final exact `Positive.lean`
was strictly re-elaborated, and `Audit.lean` prints 14 main endpoints,
all using only `propext`, `Classical.choice`, `Quot.sound`. The extension to the hull and hereditary receiver has 24 final endpoint audits, likewise exactly those three axioms. The native
square theorem was independently re-elaborated and semantically audited.

For the integrated build, run:

```
lake build Formalizations.MeetingMADSeries
lake env lean --root Papers Papers/Formalizations/MeetingMADSeries/Audit.lean
```

`Formalizations.MeetingMADBoundary` concerns actual completed ordinary
terminal-label systems, with explicit hypotheses. It is not an assertion
that the square-MAD output is Cohen-destructible or that a Cohen-
indestructible MAD has the same measurable lower bound. Negative-model
forcing formalization is kept separate with its own verified scope.