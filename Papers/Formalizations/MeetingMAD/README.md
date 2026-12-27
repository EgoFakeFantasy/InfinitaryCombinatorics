# Meeting MAD formalization

Pinned: InfinitaryCombinatorics main eea0fcdd451ca92872409ec69bb4d41f6d5fe119; Lean 4.36.0.

## Verified local theorem

* clique_no_survival: for every finite positive arity, every growing
  bank of finite vertex pools, and every sequence of natural-number caps,
  the empty derivatives fail those eventual caps.
* canonical_clique_derivative_collapse: on initial numerical domains
  there is one derivative index whose cap fails at every sufficiently
  large finite domain.
* clique_robust_directed_escape: an arbitrary positive raw array has a
  positive subarray eventually disjoint from all members of an internally
  countably directed family of clique-small arrays.

These are direct Lean proofs using no CH, inner-model or forcing
assumptions. The construction uses a verified finite Ramsey reduction,
actual safe cap states, a countable-chain upper bound, one-point dense
extensions, and the single-link induction. The carrier is represented
as a bank of finite edge blocks, with eventual inclusion/disjointness.

To verify:

    lake build Formalizations.MeetingMAD
    lake env lean --root Papers Papers/Formalizations/MeetingMAD/Audit.lean

The nine endpoint/critical axiom prints were all exactly
[propext, Classical.choice, Quot.sound]. The first command completed
6391 jobs on the pinned toolchain.

## Additional kernel-verified local theory

* All finite mixed complete-box signatures via grouped artificial edges.
* Square U□ on its genuine tagged finite-block carrier: proper tall set
  ideal, explicit F_sigma closed exhaustion, actual hereditary CDE,
  positive pseudointersections and countable directed-chunk escape.
* Exact one-coordinate and finite-product prefix projection; numerical
  slack monotonicity is necessary and sufficient for the abstract
  universal downward level implication (positive arities).
* The actual tagged-set bridge identifies eventual block inclusion and
  disjointness with finite-error inclusion and finite intersections.

The same entrypoint now built 6423 jobs. Audit.lean prints 26 critical
endpoints, each depending only on [propext, Classical.choice, Quot.sound].
The finite and square proofs were independently checked semantically.

## Actual local extraction and full-branch detectors

* Finite arity simultaneous almost-homogeneity below min(b,s), and
  actual small-family escape on clique and square sources.
* Countably read actual opposite families with the `DetectorTables`
  interface: the finite detector and full diagonal-square detector,
  with literal physical leaf membership and separated target packets.
* Target map ideal: positive pseudointersections, actual positive
  finite-to-one pruning, small-family and directed extraction, and
  unbounded-family head capture of genuine finite square witnesses.

## Exact deterministic complete-prefix grammar

The numerical reserve law is necessary and sufficient for finite-union
closure in this precise proper downward-consistent grammar. Fixed
coordinates with zero excess are treated as singleton full tuples in
finite product Ramsey. Every essential coordinate has unbounded reserve.
`grammarIdeal_katetov_square` constructs an actual Katetov map from
U-square into any such proper grammar; `squareGrammar_ideal_eq` identifies
U-square itself as a member of this grammar. `grammarIdeal_Fsigma` gives
literal closed-set exhaustion for every finite tagged carrier.

## Scope

The source class, local receiver and actual full detector are verified.
The chronological table placement and whole MAD construction, including
the cover/weak-square and inner-model bridge, are separate formalization
modules. No end-to-end no-inner-measurable endpoint is asserted by this
local checkpoint.