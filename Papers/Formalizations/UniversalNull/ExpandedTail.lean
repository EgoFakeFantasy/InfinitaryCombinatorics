import Formalizations.UniversalNull.OverBase
import Formalizations.UniversalNull.PetalArrows

/-! Use one fresh input and one fixed factor on an entire suffix.
Every path out of the active cut is now a square over its diagonal
extension. The distribution on that input can involve the whole top. -/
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

variable {L : Type u} (P : CutMark s L) [IsEmpty L] (b : DiagramBase D P.Y)

abbrev CutLaw.input (s : CutLaw) := inputs s.b s.a Unit

def CutMark.sampling : Endpoint (P.U Unit) (Extension s.input P.Y) :=
  ⟨P.frame.sample Unit,P.frame.sample_inj Unit⟩

def CutMark.pinning : Endpoint (P.U Unit) (P.A Unit) :=
  ⟨P.frame.pinned Unit,P.frame.pinned_inj Unit⟩

theorem CutMark.activated_low : P.activate.low.Strict := P.data.activation_strict.2

theorem CutMark.activated_y : P.activateMap.y.Strict := P.data.activation_old

theorem CutMark.tail_factor : ((b.random s.input).change P.sampling).Factor P.pinning :=
  (b.random s.input).factor_above P.sampling P.pinning P.data.activation_strict.1

def CutMark.tail : Diagram s G (b.start.expanded P.frame) :=
  ((b.random s.input).change P.sampling).product P.pinning

def CutMark.tailMap (g : D.Good) : DiagramMap D (P.tail b) :=
  (D.randomMap s.input g).thenMap (((b.random s.input).change P.sampling).productMap
    P.pinning (g.random s.input) (P.tail_factor b))

theorem CutMark.tail_good (g : D.Good) (k : P.Small) : (P.tail b).Good :=
  ((b.random s.input).change P.sampling).product_good P.pinning
    (g.random s.input) (P.tail_factor b) (k.2 Unit)

theorem CutMark.tail_extends (g : D.Good) : (P.tailMap b g).Extends :=
  (Diagram.random_extends s.input g).trans
    (((b.random s.input).change P.sampling).product_extends P.pinning
      (g.random s.input) (P.tail_factor b))

def CutMark.tailBase : DiagramBase (P.tail b) P.activate.Y :=
  (b.random s.input).bridge P.sampling P.pinning

theorem CutMark.tail_over (g : D.Good) :
    (P.tailMap b g).OverBase b (P.tailBase b) P.activateMap.y :=
  (b.random_over s.input g).trans ((b.random s.input).bridge_over P.sampling P.pinning
    (g.random s.input) (P.tail_factor b))

theorem CutMark.tail_strict (g : D.Good) (t : b.Strict) : (P.tailBase b).Strict :=
  (P.tail_over b g).strict t

theorem CutMark.tail_old (g : D.Good) :
    (P.tailMap b g).out.map = b.start.old P.frame := rfl

theorem CutMark.tail_link : (P.tailBase b).start.map = b.start.link P.frame := rfl

theorem CutMark.tail_inserted :
    (P.activate.low.thenMap (P.tailBase b).start).map = b.start.inserted P.frame :=
  CompleteLatticeHom.ext (b.start.link_right P.frame)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
