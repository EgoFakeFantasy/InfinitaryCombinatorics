import Formalizations.UniversalNull.EqualMark

/-! The table of a fixed incidence pattern. Coinciding tables
induce a diagram arrow, onto on all the algebras. Stringent path
requirements are discharged by transport across isomorphisms. -/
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

open MeasurableSpace Synchronous
variable {Z : Type u} [CompleteBooleanAlgebra Z]

structure DiagramInk (D : Diagram s G Q) where
  outer : Ink Q
  mark : ∀ i, MarkInk (D.cut i)

def Diagram.ink (g : D.Good) : DiagramInk D :=
  ⟨Ink.make g.size,fun i => CutMark.ink (g.small i)⟩

structure DiagramTable (s : CutLaw) (G : Routes I) where
  outer : InkTable.{u}
  mark : ∀ i, MarkTable s (G.items i)
  top : ∀ i, G.main i → InkTable.{u}
  path : ∀ e i, G.seen e i → InkTable.{u}

def DiagramInk.code (c : DiagramInk D) : DiagramTable s G where
  outer := Ink.order c.outer
  mark i := (c.mark i).code
  top i a := Ink.graph (c.mark i).y c.outer (D.top i a).map
  path e i a := Ink.graph (c.mark i).y ((c.mark e).a Unit) (D.path e i a).map

variable {c : DiagramInk D} {d : DiagramInk D'} (e : c.code = d.code)

include e in
theorem DiagramInk.outer_eq : Ink.order c.outer = Ink.order d.outer :=
  congrArg DiagramTable.outer e

include e in
theorem DiagramInk.mark_eq (i : I) : (c.mark i).code = (d.mark i).code :=
  congrArg (fun t => t.mark i) e

def DiagramInk.map (g : D.Good) : DiagramMap D D' where
  out := Ink.step (DiagramInk.outer_eq e)
  mark i := MarkInk.map (DiagramInk.mark_eq e i)
  main i p := Endpoint.isomorphic _ _ _ _
    (Ink.onto (MarkInk.yeq (DiagramInk.mark_eq e i))) (Ink.onto (DiagramInk.outer_eq e))
    (Ink.square (Ink.same (MarkInk.yeq (DiagramInk.mark_eq e i))) (Ink.same (DiagramInk.outer_eq e))
      (congrArg (fun t => t.top i p) e))
  seen l i p := Endpoint.isomorphic _ _ _ _
    (Ink.onto (MarkInk.yeq (DiagramInk.mark_eq e i)))
    (Ink.onto (MarkInk.aeq (DiagramInk.mark_eq e l) Unit))
    (Ink.square (Ink.same (MarkInk.yeq (DiagramInk.mark_eq e i)))
      (Ink.same (MarkInk.aeq (DiagramInk.mark_eq e l) Unit)) (congrArg (fun t => t.path l i p) e))
  root := Endpoint.iso_absolute _ (Ink.onto (DiagramInk.outer_eq e)) g.charged
  ends i := Endpoint.iso_absolute _ (Ink.onto (MarkInk.aeq (DiagramInk.mark_eq e i) Unit))
    (g.terminal i)

theorem DiagramInk.image (g : D.Good) {x : Q} {y : Q'} (k : c.outer x = d.outer y) :
    (DiagramInk.map e g).out.map x = y := Ink.value (Ink.same (DiagramInk.outer_eq e)) k

theorem DiagramInk.surj (g : D.Good) : Function.Surjective (DiagramInk.map e g).out.map :=
  Ink.onto (DiagramInk.outer_eq e)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
