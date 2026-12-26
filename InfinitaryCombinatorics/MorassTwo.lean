import InfinitaryCombinatorics.Constructible.MorassTwoDerives
import InfinitaryCombinatorics.Principles.MorassTwo.Slide
import MorassTwoFinite
import MorassTwoPauses

/-! # Simplified gap-two morasses

* `MorassTwo.Stages.Simplified` is the native predicate.
* `MorassTwo.Atlas.criterion` assembles the final row from bounded pieces.
* `Jensen.MorassTwo.extension_in_L_derives` constructs the lower
  diagram, with a protected initial segment.
* `Jensen.MorassTwo.bounded_in_L_derives_iff` reduces the existence
  statement to one using proper stages and bounded pieces.

Constructing those stages and pieces in L remains a separate problem.
See `docs/MorassTwo.md` for the proof boundaries.
-/
