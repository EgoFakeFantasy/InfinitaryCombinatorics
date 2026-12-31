import Formalizations.UniversalNull.PetalArrows
import Formalizations.UniversalNull.SafeStack

/-! Adjoining a petal after the common prefix. Even when the bottom
of the petal has no strict quotient over its lower cut, every actual
path from the earlier marks extends strictly through its upper cut. -/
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

theorem Diagram.first_id (D : Diagram s G Q) :
    (D.firstBase h).enter i = Endpoint.ident _ :=
  Endpoint.cancel (k := (D.cut i).low.thenMap (D.top i h.main)) ((D.firstBase h).main i _)

def Diagram.gapStack (g : E.Good) :
    DiagramMap E ((E.gap i).stack (E.later.firstBase h)) :=
  E.toStack (E.later.firstBase h) h (E.later.first_id h) g

variable {K : Type u} {H : Routes K} {V : Diagram s H R}
    (b : DiagramBase V (E.later.cut i).Y)

def Diagram.afterGap := (E.gap i).stack (b.change (E.later.cut i).low)

include g in
theorem Diagram.after_gap_good (v : V.Good) (t : b.Strict) : (E.afterGap b).Good := by
  refine (E.gap i).safe_stack _ (E.gap_good i g) v ⟨?_,?_⟩
  · intro k p
    exact (g.cross (.inl k) (.inr i) p).trans t.main
  intro e k p
  exact (g.cross (.inl k) (.inr i) p).trans (t.ends e)

def Diagram.afterGapMap {V : Diagram s G R} (b : DiagramBase V (E.later.cut i).Y)
    (g : E.Good) (m : DiagramMap E.later V)
    (a : m.Fixes (E.later.firstBase h) (b.change (E.later.cut i).low)) (k : m.Extends) :
    DiagramMap E (E.afterGap b) :=
  (E.gapStack h g).thenMap (m.prepend a k (E.gap_good i g))

def Diagram.copied := E.afterGap (E.later.sharp h)

include g in
theorem Diagram.copied_good : (E.copied h).Good :=
  E.after_gap_good g (E.later.sharp h) (E.later.copy_size h (g.pull Sum.inr))
    (E.later.copy_strict h (g.pull Sum.inr))

def Diagram.copiedMap (g : E.Good) : DiagramMap E (E.copied h) :=
  E.afterGapMap h (E.later.sharp h) g (E.later.copyMap h (g.pull Sum.inr))
    (E.later.copy_fixes h (g.pull Sum.inr)) (E.later.copy_extends h (g.pull Sum.inr))


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
