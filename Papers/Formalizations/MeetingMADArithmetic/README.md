# Arithmetic boundary (Lean 4.37.1)

This directory is a self-contained source-level extension of the checked
MeetingMAD finite derivative, cone and square modules. All assertions here
are about combinatorial ranks and ordinary Katětov maps.

## The exact statements

* Affine.lean: finite bounded integer dissociation, common factorial
  denominator, and insertion outside a bounded affine hull.
* Vector.lean and Cube.lean: additive parallelograms lift to coefficient
  vectors; deterministic signs by the parallelogram identity; every
  positive-step affine cube in a bounded hull of a sufficiently dissociated
  finite set has dimension at most (2 * cost L)^2. Repeated positive steps
  are allowed.
* Derivative.lean and Patterns.lean: exact finite cube rank; literal
  emptiness of every finite derivative of the empty set for one explicit
  cap sequence. Nonconstant APs and finite sums of distinct positive
  generators embed into cubes, so their normalized ranks have the same
  empty-survival property.
* DissociatedState.lean: states whose finite physical rows are eventually
  arbitrarily strongly dissociated, ordered by eventual row inclusion.
  This actual preorder has countable-chain upper bounds and dense hits
  against growing local cube banks. This uses no CH and no Ramsey
  finite-union assumption for the arithmetic rank.
* ConeEscape.lean and SquareCone.lean: CH-free stronger-cone escape for
  finite clique, mixed finite box, and diagonal square source. The
  stronger-cone quantifier is explicit and is not silently identified
  with the internally countably directed receiver.
* Localization.lean and Selection.lean: a cube on separated nonnegative
  rows has a half-dimensional top subcube inside one literal row.
  Every proposed map pulling bounded-cube sets to square-small ones
  admits a positive actual square raw with strictly separated finite
  target image packets. No finite-to-one hypothesis on the original map.
* Boundary.lean: no such map exists. In particular the ordinary
  bounded-AP, bounded-affine-cube, and bounded-Folkman predicates on
  natural sets do not admit a Katětov map into the square ideal.
  Here the arithmetic predicates are represented by actual integer
  images; AP dimension is length minus one, finite-sums dimension is
  generator count minus one. CubeSmall implies both bounded AP and
  bounded finite sums.
* Native.lean: actual SetIdeal/Katětov wrappers. Any ideal containing
  the corresponding bounded-rank sets is not below the square ideal,
  and transitivity gives all named nonreductions already below square.

These results are a precise **method boundary**, not nonexistence of
van der Waerden MAD (or another arithmetic MAD). They do not assert
that every abstract robust-CDE ideal has cone escape.

GeneralCE.lean proves the general criterion using
an actual chain-closed-cone receiver together with positive
pseudointersections. Dyadic.lean supplies the two alternating separated
dyadic rails, and the proof trims to a positive finite-fiber raw before
transporting the dissociated state maps. No extra cardinal assumption.

## Validation

Exact compiler: Lean 4.37.1. Source-level replay of Affine, Vector, Cube,
Derivative, Patterns, DissociatedState, ConeEscape, SquareCone,
Localization, Selection, Boundary, Audit: 12/12 exit zero. Native, Dyadic, GeneralCE, GeneralAudit: 4/4 exit zero.
The audits print 43 main declarations' axioms, all the standard Lean trio
(propext, Classical.choice, Quot.sound). No admitted proofs.

