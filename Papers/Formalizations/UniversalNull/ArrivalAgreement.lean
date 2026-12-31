import Formalizations.UniversalNull.PetalRanges
import Formalizations.UniversalNull.PlacedHit

/-! Common tags in the two-step argument. First express the template
arrow on the original lower cut. Then take an arbitrary later arrow
and the two actual maps into the inserted top. -/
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

variable {J : Type u} {F : Routes J} (E : Diagram s (F.stack G) Q)
    {i : I} (h : G.First i)

variable (g : E.Good)

variable {L O : Type u} {M : Routes L} {H : Routes O}
    {V : Diagram s (M.stack ((G.wrap (ULift.{u} Empty)).stack H)) Q'}
    (f : RouteMap F M)
    (m : DiagramMap (E.birth h g)
      (V.along (f.stack (RouteMap.inl (G.wrap (ULift.{u} Empty)) H))))

def Diagram.commonBirth (g : E.Good) :=
  (E.later.cut i).low.thenMap (E.later.bud h (g.pull Sum.inr)).low

theorem Diagram.read_common :
    (E.later.firstBase h).start.thenMap (E.templateMap h g).out =
      (E.commonBirth h g).thenMap (E.later.bud h (g.pull Sum.inr)).turn :=
  (E.later.sprout_fixes h (g.pull Sum.inr)).top.trans
    (congrArg (E.commonBirth h g).thenMap
      ((E.later.sharp h).nest_eq (E.later.copy_strict h (g.pull Sum.inr))))

theorem CutMap.meet {L B : Type u} {P U : CutMark s L} [CompleteBooleanAlgebra B]
    (v : CutMap P U) (y : Endpoint Q P.X) (x : Endpoint Q R) (z : Endpoint R (P.A Unit))
    (t : Endpoint P.Y W) (a : Endpoint U.Y W) (d : Endpoint W B)
    (c : Endpoint (U.A Unit) B)
    (p : x.thenMap z = (y.thenMap P.low).thenMap P.turn)
    (q : t = v.y.thenMap a)
    (r : (U.low.thenMap a).thenMap d = (U.low.thenMap U.turn).thenMap c) :
    x.thenMap (z.thenMap (v.a.thenMap c)) = (y.thenMap P.low).thenMap (t.thenMap d) := by
  apply Endpoint.ext
  intro b
  have f : z.map (x.map b) = P.turn.map (P.low.map (y.map b)) :=
    congrArg (fun j => j.map b) p
  have g : ∀ e, v.a.map (P.turn.map e) = U.turn.map (v.y.map e) :=
    fun e => congrArg (fun j => j.map e) v.turn
  have w : ∀ e, v.y.map (P.low.map e) = U.low.map (v.x.map e) :=
    fun e => congrArg (fun j => j.map e) v.lower
  change c.map (v.a.map (z.map (x.map b))) = d.map (t.map (P.low.map (y.map b)))
  rw [f,g,q]
  change _ = d.map (a.map (v.y.map (P.low.map (y.map b))))
  rw [w]
  exact congrArg (fun j => j.map (v.x.map (y.map b))) r.symm

theorem Diagram.arrival_agreement (k : V.Good) :
    (E.later.firstBase h).start.thenMap (E.arrival h g f m k) =
      (E.commonBirth h g).thenMap (m.out.thenMap (V.wholeOld k).out) :=
  CutMap.meet (m.mark (.inr none)) (E.later.cut i).low (E.later.firstBase h).start
    (E.templateMap h g).out m.out V.later.atTop (V.wholeOld k).out (V.wholeChild k).out
    (E.read_common h g) (Endpoint.ext (m.main (.inr none) True.intro).comm) (V.whole_agree k)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
