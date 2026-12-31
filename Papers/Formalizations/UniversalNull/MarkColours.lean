import Formalizations.UniversalNull.IsomorphicPath
import Formalizations.UniversalNull.StateColours

/-! A table over fixed labels for one mark including all its
finite input algebras, all sampling maps and every specified state.
The finite inputs are indexed by the small system PinDomain. -/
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

open Birth
variable {L : Type u} {P T : CutMark s L}

abbrev InkTable := Set (Label.{u} × Label.{u})

structure MarkInk (P : CutMark s L) where
  x : Ink P.X
  y : Ink P.Y
  a : ∀ F [PinSet F], Ink (P.A F)
  z : ∀ F [PinSet F], Ink (P.U F)

def CutMark.ink (g : P.Small) : MarkInk P :=
  ⟨Ink.make g.lower,Ink.make g.1,fun F _ => Ink.make (g.2 F),fun F _ => Ink.make (g.row F)⟩

structure MarkTable (s : CutLaw) (L : Type u) where
  x : InkTable.{u}
  y : InkTable.{u}
  a : ∀ F : Type, [PinSet F] → InkTable.{u}
  z : ∀ F : Type, [PinSet F] → InkTable.{u}
  lower : InkTable.{u}
  act : Move → InkTable.{u}
  actA : ∀ F : Type, [PinSet F] → Move → InkTable.{u}
  ground : ∀ F : Type, [PinSet F] → InkTable.{u}
  position : ∀ F G : Type, [PinSet F] → [PinSet G] → (F ↪ G) → InkTable.{u}
  pin : ∀ F : Type, [PinSet F] → InkTable.{u}
  sample : ∀ F : Type, [PinSet F] → InkTable.{u}
  read : ∀ F J : Type, [PinSet F] → [PinSet J] → InkTable.{u}
  groundProb : ∀ F : Type, [PinSet F] → StateTable.{u}
  posProb : ∀ F G : Type, [PinSet F] → [PinSet G] → (F ↪ G) → StateTable.{u}
  shift : ∀ D, TableShift (law s.b s.a) D
  forward : Table → StateTable.{u}
  reverse : StateTable.{u}
  list : L → ℕ → ℕ → Window → Label.{u}
  allow : L → ℕ → Window → Label.{u}
  digit : ℕ → ℕ → Label.{u}

def MarkInk.code (c : MarkInk P) : MarkTable s L where
  x := Ink.order c.x
  y := Ink.order c.y
  a F _ := Ink.order (c.a F)
  z F _ := Ink.order (c.z F)
  lower := Ink.graph c.x c.y P.lower
  act g := Ink.graph c.y c.y (P.frame.baseAct.map g)
  actA F _ g := Ink.graph (c.a F) (c.a F) ((P.frame.act F).map g)
  ground F _ := Ink.graph c.y (c.a F) (P.frame.ground F)
  position F G _ _ f := Ink.graph (c.a F) (c.a G) (P.frame.position f)
  pin F _ := Ink.graph (c.z F) (c.a F) (P.frame.pinned F)
  sample F _ := Ink.graph (c.z F) (Ink.random (inputs s.b s.a F) c.y) (P.frame.sample F)
  read F J _ _ := Ink.graph (c.z (F ⊕ J)) (Ink.random (inputs s.b s.a J) (c.a F))
    (P.frame.read F J)
  groundProb F _ := Ink.state (c.a F) c.y (P.data.groundProb F).val
  posProb F G _ _ f := Ink.state (c.a G) (c.a F) (P.data.posProb f).val
  shift := P.data.shift
  forward D := Ink.state c.y (c.a (Fin D.n)) (P.data.forward D).val
  reverse := Ink.state (c.a Unit) (Ink.random (inputs s.b s.a Unit) c.y) P.data.reverse.val
  list j l n V := c.x ((P.list j).shell.val l n V)
  allow j l V := c.x ((P.list j).bound.allow l V)
  digit j n := c.y (P.digits.val j n)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
