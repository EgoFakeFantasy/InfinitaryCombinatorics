import InfinitaryCombinatorics.Constructible.MorassTwoPrepared
import InfinitaryCombinatorics.Principles.MorassTwo.Slide
import MorassTwoFinite

/-! # Simplified gap-two morasses

* `MorassTwo.Stages.Simplified` is the native predicate.
* `MorassTwo.Atlas.criterion` assembles the final row from bounded pieces.
* `Jensen.MorassTwo.extension_in_L_derives` constructs the lower
  diagram, with a protected initial segment.
* `prepare_in_L_derives` supplies two compatible marked lower diagrams.
  For these diagrams `levelCompletion_in_L_derives` reduces the upper
  problem to level coverage in one directed family of pieces.
* `Jensen.MorassTwo.bounded_in_L_derives_iff` reduces the existence
  statement to one using proper stages and bounded pieces.

Constructing those stages and pieces in L remains a separate problem.
See `docs/MorassTwo.md` for the proof boundaries.
-/
