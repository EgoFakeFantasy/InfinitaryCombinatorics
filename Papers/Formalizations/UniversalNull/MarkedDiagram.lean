import Formalizations.UniversalNull.EdgeProduct
import Formalizations.UniversalNull.EdgeRandom
import Formalizations.UniversalNull.AbsolutePath
import Formalizations.UniversalNull.CutSize

/-! All paths in an ordered diagram. The index set includes the
marks in child lists. A path stops at the outer top, or at the top
of the child of one particular mark. Earlier turns are recorded by
the incidence predicate on that endpoint. The graph need not be finite. -/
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

structure Routes (I : Type u) where
  items : I → Type u
  main : I → Prop
  seen : I → I → Prop
  prior : I → I → Prop
  self : ∀ i, seen i i
  past : ∀ {i j}, prior i j → seen j i

structure Diagram (s : CutLaw) (G : Routes I) (Q : Type u) [CompleteBooleanAlgebra Q] where
  cut : ∀ i, CutMark s (G.items i)
  top : ∀ i, G.main i → Endpoint (cut i).Y Q
  path : ∀ e i, G.seen e i → Endpoint (cut i).Y ((cut e).A Unit)
  leg : ∀ i j, G.prior i j → Endpoint (cut i).Y (cut j).X
  self : ∀ i, path i i (G.self i) = (cut i).turn
  top_eq : ∀ i j (h : G.prior i j) (a : G.main i) (b : G.main j),
    (leg i j h).thenMap ((cut j).low.thenMap (top j b)) = top i a
  path_eq : ∀ e i j (h : G.prior i j) (a : G.seen e i) (b : G.seen e j),
    (leg i j h).thenMap ((cut j).low.thenMap (path e j b)) = path e i a

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

structure Diagram.Good (D : Diagram s G Q) : Prop where
  charged : Charged Q
  terminal : ∀ i, Charged ((D.cut i).A Unit)
  size : #Q ≤ 𝔠
  small : ∀ i, (D.cut i).Small
  main : ∀ i a, (D.top i a).Strict
  seen : ∀ e i a, (D.path e i a).Strict

theorem Diagram.Good.upper (h : D.Good) (i : I) : Charged (D.cut i).Y :=
  (h.terminal i).restrict _ (D.cut i).turn.inj

theorem Diagram.Good.cross (h : D.Good) (i j) (p : G.prior i j) :
    ((D.leg i j p).thenMap (D.cut j).low).Strict := by
  apply Endpoint.Strict.below (b := (D.cut j).turn)
  rw [← D.self]
  change ((D.leg i j p).thenMap ((D.cut j).low.thenMap (D.path j j _))).Strict
  rw [D.path_eq j i j p (G.past p)]
  exact h.seen _ _ _

structure DiagramMap (D : Diagram s G Q) (D' : Diagram s G Q') where
  out : Endpoint Q Q'
  mark : ∀ i, CutMap (D.cut i) (D'.cut i)
  main : ∀ i p, (D.top i p).Lifts (D'.top i p) (mark i).y out
  seen : ∀ e i p, (D.path e i p).Lifts (D'.path e i p) (mark i).y (mark e).a
  root : Absolute out.map
  ends : ∀ i, Absolute (mark i).a.map

theorem DiagramMap.leg (m : DiagramMap D D') (i j) (p : G.prior i j) :
    (D.leg i j p).thenMap (m.mark j).x = (m.mark i).y.thenMap (D'.leg i j p) := by
  let a := G.past p
  let b := G.self j
  have k : (D.path j i a).thenMap (m.mark j).a =
      (m.mark i).y.thenMap (D'.path j i a) := Endpoint.ext (m.seen j i a).comm
  rw [← D.path_eq j i j p a b,← D'.path_eq j i j p a b,D.self,D'.self] at k
  apply Endpoint.cancel (k := (D'.cut j).low.thenMap (D'.cut j).turn)
  apply Endpoint.ext
  intro x
  have z := congrArg (fun f => f.map x) k
  change (m.mark j).arrow.pos Unit ((D.cut j).frame.ground Unit
    ((D.cut j).lower ((D.leg i j p).map x))) = _ at z
  rw [(m.mark j).arrow.ground,(m.mark j).comm] at z
  exact z

def DiagramMap.ident (D : Diagram s G Q) (h : D.Good) : DiagramMap D D where
  out := Endpoint.ident _
  mark i := CutMap.ident _
  main i p := (D.top i p).self
  seen e i p := (D.path e i p).self
  root := PathSquare.ident h.charged.seed_inj
  ends i := PathSquare.ident (h.terminal i).seed_inj

def DiagramMap.thenMap (m : DiagramMap D D') (n : DiagramMap D' D'') : DiagramMap D D'' where
  out := m.out.thenMap n.out
  mark i := (m.mark i).thenMap (n.mark i)
  main i p := (m.main i p).trans (n.main i p)
  seen e i p := (m.seen e i p).trans (n.seen e i p)
  root := m.root.trans n.root
  ends i := (m.ends i).trans (n.ends i)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
