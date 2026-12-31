import Formalizations.UniversalNull.SafeStack
import Formalizations.UniversalNull.InsertionPrefix

/-! Reinstate the entire prefix. Both arrows have the same target
algebra and are restrictions of incidence diagrams at that target.
Neither one changes any earlier mark. -/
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

def Diagram.priorGap := E.gap (.inl none)

def Diagram.replaceBase : DiagramBase E.later.front.child E.later.focus.X :=
  E.later.front.childBase.change E.later.focus.low

def Diagram.replace := E.priorGap.stack E.replaceBase

theorem Diagram.later_good (g : E.Good) : E.later.Good := g.pull Sum.inr

variable [IsEmpty L]

def Diagram.completeInsert := E.priorGap.stack E.later.insertFrom

theorem Diagram.replace_good (g : E.Good) : E.replace.Good := by
  apply E.priorGap.safe_stack E.replaceBase (E.gap_good (.inl none) g)
    (E.later.front.child_good (E.later.front_good (E.later_good g)))
  constructor
  · intro i a
    have h := E.gap_end (G.wrap_first L F) E.later.here rfl (.inl none) i a
    exact (congrArg Endpoint.Strict h).mpr (g.seen _ _ _)
  intro e i a
  have h := E.gap_end (G.wrap_first L F) E.later.here rfl (.inl (some e)) i a
  exact (congrArg Endpoint.Strict h).mpr (g.seen _ _ _)

def Diagram.wholeOld (g : E.Good) :
    DiagramMap E (E.priorGap.stack (E.later.insertFrom.pull Sum.inr)) :=
  let t := E.later_good g
  (E.toStack E.later.here (G.wrap_first L F) rfl g).thenMap
    ((E.later.insertOld t).prepend (E.later.insertOld_fixes t)
      (E.later.insertOld_extends t) (E.gap_good (.inl none) g))

def Diagram.wholeChild (g : E.Good) :
    DiagramMap E.replace (E.priorGap.stack (E.later.insertFrom.pull Sum.inl)) :=
  let t := E.later_good g
  (E.later.insertChild t).prepend (E.later.insertChild_fixes t)
    (E.later.insertChild_extends t) (E.gap_good (.inl none) g)

theorem Diagram.whole_agree (g : E.Good) :
    E.later.here.start.thenMap (E.wholeOld g).out =
      E.replaceBase.start.thenMap (E.wholeChild g).out :=
  E.later.insert_agree (E.later_good g)

theorem Diagram.complete_good (g : E.Good) : E.completeInsert.Good :=
  E.priorGap.safe_stack E.later.insertFrom (E.gap_good (.inl none) g)
    (E.later.insert_good (E.later_good g))
    (Diagram.Safe.merge (Diagram.Safe.of_map (E.replace_good g) (E.wholeChild g))
      (Diagram.Safe.of_map g (E.wholeOld g)))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
