import Formalizations.UniversalNull.DiagramRandom

/-! Common product on all marks and endpoints of an incidence diagram.
The same right factor is fixed by every action. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

variable {R W X Y Z H K : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra X] [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra Z]
    [CompleteBooleanAlgebra H] [CompleteBooleanAlgebra K]

variable (w : Endpoint R W) (x : Endpoint R X) (y : Endpoint R Y) (z : Endpoint R Z)

theorem Endpoint.pass_three (t : Endpoint R H)
    (f : Endpoint X Y) (g : Endpoint Y Z) (k : Endpoint Z H) (l : Endpoint X H)
    (a : x.thenMap f = y) (b : y.thenMap g = z) (c : z.thenMap k = t)
    (d : x.thenMap l = t) (e : f.thenMap (g.thenMap k) = l) :
    (w.pass x y f a).thenMap ((w.pass y z g b).thenMap (w.pass z t k c)) =
      w.pass x t l d := by
  subst l
  have u : y.thenMap (g.thenMap k) = t :=
    (congrArg (fun q => q.thenMap k) b).trans c
  rw [w.pass_then y z t g b k c u]
  exact w.pass_then x y t f a _ u d

section Graph

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable (b : DiagramBase D R) (w : Endpoint R W)

def DiagramBase.rootAt (i : I) : ProductRoot (D.cut i).frame R W where
  y := (b.y i).map
  w := w.map
  iy := (b.y i).inj
  iw := w.inj
  fix g z := (D.cut i).stable g ((b.enter i).map z)

def DiagramBase.cutAt (i : I) :=
  (D.cut i).product (b.rootAt w i) (w.colsAt (b.enter i)) (fun _ => rfl)

def DiagramBase.cutMap (i : I) : CutMap (D.cut i) (b.cutAt w i) :=
  (D.cut i).productMap (b.rootAt w i) (w.colsAt (b.enter i)) (fun _ => rfl)

def DiagramBase.product : Diagram s G (w.joined b.start) where
  cut := b.cutAt w
  top i p := w.pass (b.y i) b.start (D.top i p) (b.main i p)
  path e i p := w.pass (b.y i) (b.a e) (D.path e i p) (b.seen e i p)
  leg i j p := w.pass (b.y i) (b.enter j) (D.leg i j p) (b.leg i j p)
  self i := by
    change w.pass (b.y i) (b.a i) (D.path i i _) _ = _
    have eq := D.self i
    have aux (u : Endpoint (D.cut i).Y ((D.cut i).A Unit))
        (a : (b.y i).thenMap u = b.a i) (e : u = (D.cut i).turn) :
        w.pass (b.y i) (b.a i) u a = (b.cutAt w i).turn := by subst u; rfl
    exact aux _ _ eq
  top_eq i j p a c := w.pass_three (b.y i) (b.enter j) (b.y j) b.start
    (D.leg i j p) (D.cut j).low (D.top j c) (D.top i a) (b.leg i j p)
    rfl (b.main j c) (b.main i a) (D.top_eq i j p a c)
  path_eq e i j p a c := w.pass_three (b.y i) (b.enter j) (b.y j) (b.a e)
    (D.leg i j p) (D.cut j).low (D.path e j c) (D.path e i a) (b.leg i j p)
    rfl (b.seen e j c) (b.seen e i a) (D.path_eq e i j p a c)

end Graph

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
