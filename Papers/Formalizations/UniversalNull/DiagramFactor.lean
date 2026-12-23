import Formalizations.UniversalNull.DiagramProduct

/-! The common factor need only be strictly positive over the affected
endpoints. In particular it need not be strictly positive over the
base. This distinction is used by the copy operation. -/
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

variable (b : DiagramBase D R) (w : Endpoint R W)

structure DiagramBase.Factor (b : DiagramBase D R) (w : Endpoint R W) : Prop where
  main : (w.leftAt b.start).Strict
  ends : ∀ i, (w.leftAt (b.a i)).Strict

structure DiagramBase.Strict (b : DiagramBase D R) : Prop where
  main : b.start.Strict
  ends : ∀ i, (b.a i).Strict

theorem DiagramBase.factor_of_strict (p : w.Strict) : b.Factor w :=
  ⟨w.leftAt_strict _ p,fun _ => w.leftAt_strict _ p⟩

def DiagramBase.productMap (h : D.Good) (k : b.Factor w) :
    DiagramMap D (b.product w) where
  out := w.leftAt b.start
  mark i := b.cutMap w i
  main i p := w.pass_square (b.y i) b.start (D.top i p) (b.main i p)
  seen e i p := w.pass_square (b.y i) (b.a e) (D.path e i p) (b.seen e i p)
  root := absolute_of_over h.charged (w.leftAt b.start).inj (Classical.choice k.main)
  ends i := absolute_of_over (h.terminal i) (w.leftAt (b.a i)).inj (Classical.choice (k.ends i))

theorem DiagramBase.product_good (h : D.Good) (k : b.Factor w) (sz : #W ≤ 𝔠) :
    (b.product w).Good where
  charged := k.main.charge h.charged
  terminal i := (k.ends i).charge (h.terminal i)
  size := size_product (w.colsAt b.start) (k.main.charge h.charged) h.size sz
  small i := (h.small i).product (b.rootAt w i) (w.colsAt (b.enter i)) (fun _ => rfl)
    sz (((k.ends i).charge (h.terminal i)).restrict _ (b.cutAt w i).turn.inj)
  main i p := w.pass_strict (b.y i) b.start (D.top i p) (b.main i p) (h.main i p)
  seen e i p := w.pass_strict (b.y i) (b.a e) (D.path e i p) (b.seen e i p) (h.seen e i p)

def DiagramBase.right : DiagramBase (b.product w) W where
  start := w.rightAt b.start
  enter i := w.rightAt (b.enter i)
  main i p := by
    have a := w.pass_right (b.enter i) (b.y i) (D.cut i).low rfl
    exact (congrArg (fun e => e.thenMap (w.pass (b.y i) b.start (D.top i p) (b.main i p))) a).trans
      (w.pass_right (b.y i) b.start (D.top i p) (b.main i p))
  seen e i p := by
    have a (i) := w.pass_right (b.enter i) (b.y i) (D.cut i).low rfl
    have u := (congrArg (fun k => k.thenMap (w.pass (b.y i) (b.a e)
      (D.path e i p) (b.seen e i p))) (a i)).trans
      (w.pass_right (b.y i) (b.a e) (D.path e i p) (b.seen e i p))
    have v := (congrArg (fun k => k.thenMap (w.pass (b.y e) (b.a e)
      (D.cut e).turn rfl)) (a e)).trans (w.pass_right (b.y e) (b.a e) (D.cut e).turn rfl)
    exact u.trans v.symm

theorem DiagramBase.right_end (i) : (b.right w).a i = w.rightAt (b.a i) :=
  (congrArg (fun k => k.thenMap (w.pass (b.y i) (b.a i) (D.cut i).turn rfl))
    (w.pass_right (b.enter i) (b.y i) (D.cut i).low rfl)).trans
      (w.pass_right (b.y i) (b.a i) (D.cut i).turn rfl)

theorem DiagramBase.right_strict (h : b.Strict) : (b.right w).Strict where
  main := w.rightAt_strict _ h.main
  ends i := by rw [b.right_end]; exact w.rightAt_strict _ (h.ends i)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
