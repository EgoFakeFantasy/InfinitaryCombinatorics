import Formalizations.UniversalNull.MarkColours

/-! Matching tables transport both the sampler frame and all of
the distinguished probability names. -/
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

variable {c : MarkInk P} {d : MarkInk T} (e : c.code = d.code)

include e in
theorem MarkInk.xeq : Ink.order c.x = Ink.order d.x := congrArg MarkTable.x e
include e in
theorem MarkInk.yeq : Ink.order c.y = Ink.order d.y := congrArg MarkTable.y e
include e in
theorem MarkInk.aeq (F : Type) [PinSet F] : Ink.order (c.a F) = Ink.order (d.a F) :=
  congrArg (fun k => k.a F) e
include e in
theorem MarkInk.zeq (F : Type) [PinSet F] : Ink.order (c.z F) = Ink.order (d.z F) :=
  congrArg (fun k => k.z F) e

def MarkInk.frame : FrameArrow P.frame T.frame where
  y := (Ink.step (MarkInk.yeq e)).map
  pos F _ := (Ink.step (MarkInk.aeq e F)).map
  u F _ := (Ink.step (MarkInk.zeq e F)).map
  base_inj := (Ink.step (MarkInk.yeq e)).inj
  pos_inj F _ := (Ink.step (MarkInk.aeq e F)).inj
  base_act g := Ink.square (Ink.same (MarkInk.yeq e)) (Ink.same (MarkInk.yeq e))
    (congrArg (fun k => k.act g) e)
  pos_act F _ g := Ink.square (Ink.same (MarkInk.aeq e F)) (Ink.same (MarkInk.aeq e F))
    (congrArg (fun k => k.actA F g) e)
  ground F _ := Ink.square (Ink.same (MarkInk.yeq e)) (Ink.same (MarkInk.aeq e F))
    (congrArg (fun k => k.ground F) e)
  position {F G} _ _ f := Ink.square (Ink.same (MarkInk.aeq e F)) (Ink.same (MarkInk.aeq e G))
    (congrArg (fun k => k.position F G f) e)
  pin F _ := Ink.square (Ink.same (MarkInk.zeq e F)) (Ink.same (MarkInk.aeq e F))
    (congrArg (fun k => k.pin F) e)
  sampling F _ := Ink.square (Ink.same (MarkInk.zeq e F))
    ((Ink.same (MarkInk.yeq e)).random (inputs s.b s.a F))
    (congrArg (fun k => k.sample F) e)
  reading F J _ _ := Ink.square (Ink.same (MarkInk.zeq e (F ⊕ J)))
    ((Ink.same (MarkInk.aeq e F)).random (inputs s.b s.a J))
    (congrArg (fun k => k.read F J) e)

theorem MarkInk.preserve : (MarkInk.frame e).Preserves P.data T.data where
  ground F _ := Ink.coherent (Ink.same (MarkInk.aeq e F)) (Ink.same (MarkInk.yeq e))
    (congrArg (fun k => k.groundProb F) e)
    (P.data.groundProb F).property (T.data.groundProb F).property
  position {F G} _ _ f := Ink.coherent (Ink.same (MarkInk.aeq e G))
    (Ink.same (MarkInk.aeq e F)) (congrArg (fun k => k.posProb F G f) e)
    (P.data.posProb f).property (T.data.posProb f).property
  shift := congrArg MarkTable.shift e
  forward D := Ink.coherent (Ink.same (MarkInk.yeq e)) (Ink.same (MarkInk.aeq e (Fin D.n)))
    (congrArg (fun k => k.forward D) e)
    (P.data.forward D).strict (T.data.forward D).strict
  reverse := Ink.coherent (Ink.same (MarkInk.aeq e Unit))
    ((Ink.same (MarkInk.yeq e)).random (inputs s.b s.a Unit))
    (congrArg MarkTable.reverse e) P.data.reverse.strict T.data.reverse.strict

def MarkInk.map : CutMap P T where
  base := (Ink.step (MarkInk.xeq e)).map
  arrow := MarkInk.frame e
  preserve := MarkInk.preserve e
  comm := Ink.square (Ink.same (MarkInk.xeq e)) (Ink.same (MarkInk.yeq e))
    (congrArg MarkTable.lower e)
  list j := BoundedHull.ext (fun l n V => Ink.value (Ink.same (MarkInk.xeq e))
    (congrArg (fun k => k.list j l n V) e)) (fun l V => Ink.value (Ink.same (MarkInk.xeq e))
      (congrArg (fun k => k.allow j l V) e))
  code := Digits.ext fun j n => Ink.value (Ink.same (MarkInk.yeq e))
    (congrArg (fun k => k.digit j n) e)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
