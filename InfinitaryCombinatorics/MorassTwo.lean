import InfinitaryCombinatorics.Constructible.MorassTwoObstruction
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
* `Jensen.MorassTwo.bounded_in_L_derives_iff` reduces the existence
  statement to one using proper stages and bounded pieces.

Constructing those stages and pieces in L remains a separate problem.
See `docs/MorassTwo.md` for the proof boundaries.
-/
