import Formalizations.UniversalNull.InsertedHit
import Formalizations.UniversalNull.FullInsertion

/-! The tree name is read at the whole top, with no restriction on
its support. The positive condition and both images live in exactly
the top of the new diagram, after reinstating every earlier mark. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {L J K : Type u} {F : Routes J} {H : Routes K}
    (E : Diagram s (H.stack ((G.wrap L).stack F)) Q)

variable [IsEmpty L] (g : E.Good)

theorem Diagram.wholeOld_image :
    (E.wholeOld g).out.map = E.later.atTop.old E.later.focus.frame := rfl

theorem Diagram.wholeChild_image :
    (E.wholeChild g).out.map = E.later.atTop.inserted E.later.focus.frame :=
  E.later.insertChild_image (E.later_good g)

variable {B M : Type u} {f : B → K ⊕ I} {V : Diagram s ((H.stack G).pull f) Q'}
    {P : CutMark s M} (k : FrameArrow P.frame E.later.focus.frame)
    (m : DiagramMap V (E.replace.pull f)) (x : ℕ → Q') (t : ℕ → P.U Unit)

theorem Diagram.test_reading (a : ∀ n, m.out.map (x n) =
    k.pos Unit (P.frame.pinned Unit (t n))) :
    (m.thenMap ((E.wholeChild g).pull f)).out.map ∘ x = Endpoint.insertReal k E.later.atTop t := by
  funext n
  change (E.wholeChild g).out.map (m.out.map (x n)) = _
  rw [E.wholeChild_image,a]
  rfl

theorem Diagram.hit (a : ∀ n, m.out.map (x n) =
    k.pos Unit (P.frame.pinned Unit (t n))) {ν : CantorCode P.Y}
    (h : Tracks P.frame t ν) (T : CompactTree Q) (q : Q)
    (pos : (ν.up (E.later.atTop.map.comp k.y)).positive T s.b q)
    {r : Q} (n : r ≠ ⊥) (l : r ≤ q) :
    ∃ w : E.later.atTop.expanded E.later.focus.frame,
      w ≠ ⊥ ∧ w ≤ (E.wholeOld g).out.map r ∧ w ≤ E.later.atTop.fresh E.later.focus.frame ∧
        w ≤ inTree (pushTree (E.wholeOld g).out.map T) ((m.thenMap ((E.wholeChild g).pull f)).out.map ∘ x) := by
  rw [E.test_reading g (P := P) k m x t a]
  exact Tracks.hit_below k E.later.atTop h T q pos n l


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
