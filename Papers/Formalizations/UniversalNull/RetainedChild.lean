import Formalizations.UniversalNull.ExpandedTail
import Formalizations.UniversalNull.ChildDiagram
import Formalizations.UniversalNull.WrapArrow

/-! Recover the entire child at an existing sampling mark. Expand it
and put the new diagonal mark around it. No identification by a
noncanonical isomorphism is required at the retained endpoint. -/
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

variable {L : Type u} (D : Diagram s (G.wrap L) Q)
 [IsEmpty L]

def Diagram.rootMark : CutMark s L := D.cut none

def Diagram.repack := D.rootMark.wrap D.childBase rfl

theorem Diagram.repack_good (g : D.Good) : D.repack.Good :=
  D.rootMark.wrap_good D.childBase rfl (D.child_good g) (D.child_strict g) (g.small none)

def Diagram.retainedChild : Diagram s G (D.rootMark.activate.A Unit) :=
  D.rootMark.tail D.childBase

def Diagram.retainedBase : DiagramBase D.retainedChild D.rootMark.activate.Y :=
  D.rootMark.tailBase D.childBase

theorem Diagram.retained_turn : D.retainedBase.start = D.rootMark.activate.turn := rfl

def Diagram.retained := D.rootMark.activate.wrap D.retainedBase D.retained_turn

theorem Diagram.retained_strict (g : D.Good) : D.retainedBase.Strict :=
  D.rootMark.tail_strict D.childBase (D.child_good g) (D.child_strict g)

theorem Diagram.retained_good (g : D.Good) : D.retained.Good :=
  D.rootMark.activate.wrap_good D.retainedBase D.retained_turn
    (D.rootMark.tail_good D.childBase (D.child_good g) (g.small none))
    (D.retained_strict g) ((show D.rootMark.Small from g.small none).activate (g.upper none))

def Diagram.retainedMap (g : D.Good) : DiagramMap D.repack D.retained :=
  let v := D.rootMark.activateMap
  let k := D.rootMark.tailMap D.childBase (D.child_good g)
  let t := D.rootMark.tail_over D.childBase (D.child_good g)
  v.wrap D.childBase rfl D.retainedBase D.retained_turn k rfl
    (absolute_of_over (g.upper none) v.y.inj (Classical.choice D.rootMark.activated_y))
    t.main t.ends

theorem Diagram.retained_extends (g : D.Good) : (D.retainedMap g).Extends where
  top := D.rootMark.activated_y
  ends := by
    rintro (⟨⟩|i)
    · exact (D.rootMark.tail_extends D.childBase (D.child_good g)).top
    exact (D.rootMark.tail_extends D.childBase (D.child_good g)).ends i

def Diagram.insertBase : DiagramBase D.retained (D.rootMark.A Unit) :=
  D.rootMark.activate.beforeBase D.retainedBase D.retained_turn

theorem Diagram.insert_strict (g : D.Good) : D.insertBase.Strict :=
  D.rootMark.activate.before_strict D.retainedBase D.retained_turn
    D.rootMark.activated_low (D.retained_strict g)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
