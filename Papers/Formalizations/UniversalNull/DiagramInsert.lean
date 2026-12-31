import Formalizations.UniversalNull.AtCut
import Formalizations.UniversalNull.RetainedChild

/-! The two occurrences of the child list in the insertion theorem.
The retained occurrence receives the diagonal input followed by the
common product. The occurrence below the mark keeps its actual data. -/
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

variable {L J : Type u} {F : Routes J} (D : Diagram s ((G.wrap L).stack F) Q)
variable [IsEmpty L]

def Diagram.beyond := D.focus.tailBase D.afterBase

def Diagram.raised := D.front.retained.stack D.beyond

def Diagram.middle : DiagramBase D.raised (D.focus.A Unit) :=
  D.beyond.stack D.front.insertBase

def Diagram.insert := D.front.child.stack D.middle

theorem Diagram.beyond_strict (g : D.Good) : D.beyond.Strict :=
  D.focus.tail_strict D.afterBase (D.rest_good g) (D.after_strict g)

theorem Diagram.raised_good (g : D.Good) : D.raised.Good :=
  D.front.retained.stack_good D.beyond (D.front.retained_good (D.front_good g))
    (D.focus.tail_good D.afterBase (D.rest_good g) (g.small (.inl none)))
    (D.beyond_strict g)

theorem Diagram.middle_strict (g : D.Good) : D.middle.Strict :=
  D.beyond.stack_strict D.front.insertBase (D.front.insert_strict (D.front_good g))
    (D.beyond_strict g)

theorem Diagram.insert_good (g : D.Good) : D.insert.Good :=
  D.front.child.stack_good D.middle (D.front.child_good (D.front_good g))
    (D.raised_good g) (D.middle_strict g)

def Diagram.insertChild (g : D.Good) : DiagramMap D.front.child (D.insert.pull Sum.inl) :=
  D.front.child.stackLeft D.middle (D.front.child_good (D.front_good g)) (D.middle_strict g)

theorem Diagram.insertChild_extends (g : D.Good) : (D.insertChild g).Extends :=
  ⟨(D.middle_strict g).main,fun _ => Endpoint.strict_id _⟩

theorem Diagram.insertChild_image (g : D.Good) :
    (D.insertChild g).out.map = D.atTop.inserted D.focus.frame :=
  D.focus.tail_inserted D.afterBase

def Diagram.insertFrom : DiagramBase D.insert D.focus.X :=
  D.middle.stack (D.front.childBase.change D.focus.low)

theorem Diagram.insertChild_fixes (g : D.Good) :
    (D.insertChild g).Fixes (D.front.childBase.change D.focus.low)
      (D.insertFrom.pull Sum.inl) :=
  ⟨rfl,fun _ => rfl⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
