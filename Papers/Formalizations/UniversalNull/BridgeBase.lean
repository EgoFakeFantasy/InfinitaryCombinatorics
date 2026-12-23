import Formalizations.UniversalNull.PlantedSample

/-! A base may lie strictly above the algebra used to form the
product. Keep its entire relative product as a new intermediate base.
All assertions here are about complete maps of the joined algebras. -/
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

variable {X : Type u} [CompleteBooleanAlgebra X]
    (b : DiagramBase D X) (j : Endpoint R X) (w : Endpoint R W)

theorem DiagramBase.bridge_end (e i) (p : G.seen e i) :
    (w.pass j ((b.change j).enter i) (b.enter i) rfl).thenMap
      ((((b.change j).cutAt w i).low).thenMap
        (((b.change j).product w).path e i p)) =
    w.pass j ((b.change j).a e) (b.a e) rfl :=
  w.pass_three j ((b.change j).enter i) ((b.change j).y i) ((b.change j).a e)
    (b.enter i) (D.cut i).low (D.path e i p) (b.a e)
    rfl rfl ((b.change j).seen e i p) rfl (b.seen e i p)

def DiagramBase.bridge :
    DiagramBase ((b.change j).product w) (w.joined j) where
  start := w.pass j ((b.change j).start) b.start rfl
  enter i := w.pass j ((b.change j).enter i) (b.enter i) rfl
  main i p := w.pass_three j ((b.change j).enter i) ((b.change j).y i) ((b.change j).start)
    (b.enter i) (D.cut i).low (D.top i p) b.start
    rfl rfl ((b.change j).main i p) rfl (b.main i p)
  seen e i p := by
    have t := b.bridge_end j w e e (G.self e)
    rw [Diagram.self] at t
    exact (b.bridge_end j w e i p).trans t.symm

theorem DiagramBase.bridge_a (e) :
    (b.bridge j w).a e = w.pass j ((b.change j).a e) (b.a e) rfl := by
  have t := b.bridge_end j w e e (G.self e)
  rw [Diagram.self] at t
  exact t

theorem DiagramBase.bridge_strict (p : b.Strict) : (b.bridge j w).Strict where
  main := w.pass_strict j ((b.change j).start) b.start rfl p.main
  ends e := by
    rw [b.bridge_a]
    exact w.pass_strict _ _ _ _ (p.ends e)

structure DiagramMap.OverBase (m : DiagramMap D D') (b : DiagramBase D R)
    (c : DiagramBase D' W) (v : Endpoint R W) : Prop where
  main : b.start.Lifts c.start v m.out
  ends : ∀ e, (b.a e).Lifts (c.a e) v (m.mark e).a

theorem DiagramBase.bridge_over (g : D.Good) (p : (b.change j).Factor w) :
    ((b.change j).productMap w g p).OverBase b (b.bridge j w) (w.leftAt j) where
  main := w.pass_square j _ b.start rfl
  ends e := by
    rw [b.bridge_a]
    exact w.pass_square j _ (b.a e) rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
