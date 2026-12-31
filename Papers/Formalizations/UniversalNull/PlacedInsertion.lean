import Formalizations.UniversalNull.PlacedArrow
import Formalizations.UniversalNull.FullInsertion

/-! Both diagram arrows witness placement into the very same diagram.
The new indices are disjoint apart from the common prefix. -/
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

variable {L J K : Type u} {F : Routes J} {H : Routes K}
    (E : Diagram s (H.stack ((G.wrap L).stack F)) Q)

variable [IsEmpty L]

def Routes.keepAfter (H : Routes K) (G : Routes I) (F : Routes J) :
    RouteMap (H.stack F) (H.stack (G.stack F)) :=
  (RouteMap.ident H).stack (RouteMap.inr G F)

def Routes.keepBefore (H : Routes K) (G : Routes I) (F : Routes J) :
    RouteMap (H.stack G) (H.stack (G.stack F)) :=
  (RouteMap.ident H).stack (RouteMap.inl G F)

theorem Diagram.place_old (g : E.Good) :
    E.Placed E.completeInsert (H.keepAfter G ((G.wrap L).stack F)) (E.wholeOld g).out :=
  Diagram.Placed.arrow (E.wholeOld g) (Diagram.stack_sub E.later.insertFrom E.priorGap Sum.inr)

theorem Diagram.place_child (g : E.Good) :
    E.replace.Placed E.completeInsert (H.keepBefore G ((G.wrap L).stack F))
      (E.wholeChild g).out :=
  Diagram.Placed.arrow (E.wholeChild g) (Diagram.stack_sub E.later.insertFrom E.priorGap Sum.inl)

theorem Routes.index_meet (H : Routes K) (G : Routes I) (F : Routes J)
    (i : K ⊕ J) (j : K ⊕ I) :
    (H.keepAfter G F).atMark i = (H.keepBefore G F).atMark j ↔
      ∃ r, i = Sum.inl r ∧ j = Sum.inl r := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [keepAfter,keepBefore,RouteMap.stack,RouteMap.ident,RouteMap.inl,RouteMap.inr,
      Routes.restriction,eq_comm]


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
