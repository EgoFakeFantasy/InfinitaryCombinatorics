import Formalizations.UniversalNull.DiagramStack
import Formalizations.UniversalNull.WrapMark

/-! A small initial diagram, and appending a null list to the actual
outer endpoint, without any assumptions about its earlier marks. -/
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

def Routes.empty : Routes (ULift.{u} Empty) where
  items := isEmptyElim
  main := isEmptyElim
  seen := isEmptyElim
  prior := isEmptyElim
  self := isEmptyElim
  past := fun {i} => isEmptyElim i

def Diagram.empty (s : CutLaw) (Q : Type u) [CompleteBooleanAlgebra Q] :
    Diagram s Routes.empty Q where
  cut := isEmptyElim
  top := isEmptyElim
  path := isEmptyElim
  leg := isEmptyElim
  self := isEmptyElim
  top_eq := isEmptyElim
  path_eq := isEmptyElim

theorem Diagram.empty_good (s : CutLaw) (t : Charged Q) (h : #Q ≤ 𝔠) :
    (Diagram.empty s Q).Good :=
  ⟨t,isEmptyElim,h,isEmptyElim,isEmptyElim,isEmptyElim⟩

variable {L : Type u} (P : CutMark s L)

def CutMark.emptyBase : DiagramBase (Diagram.empty s (P.A Unit)) P.Y where
  start := P.turn
  enter := isEmptyElim
  main := isEmptyElim
  seen := isEmptyElim

theorem CutMark.empty_strict : P.emptyBase.Strict := ⟨P.turn_strict,isEmptyElim⟩

def CutMark.single := P.wrap P.emptyBase rfl

theorem CutMark.single_good (r : Charged P.X) (p : P.low.Strict) (h : P.Small) :
    P.single.Good :=
  P.wrap_good P.emptyBase rfl
    (Diagram.empty_good s (P.turn_strict.charge (p.charge r)) (h.2 Unit)) P.empty_strict h

variable (D : Diagram s G Q) (p : L → BoundedHull Q)

def Diagram.appendList := D.stack ((CutMark.listing s p).beforeBase
    (CutMark.listing s p).emptyBase rfl)

theorem Diagram.append_good (g : D.Good) : (D.appendList p).Good := by
  let A := CutMark.listing s p
  have h : A.low.Strict := CutMark.listing_over s p
  exact D.stack_good (A.beforeBase A.emptyBase rfl) g
    (A.single_good g.charged h (CutMark.listing_small s p g.charged g.size))
    (A.before_strict A.emptyBase rfl h A.empty_strict)

def Diagram.appendMap (g : D.Good) : DiagramMap D ((D.appendList p).pull Sum.inl) :=
  let A := CutMark.listing s p
  D.stackLeft (A.beforeBase A.emptyBase rfl) g
    (A.before_strict A.emptyBase rfl (CutMark.listing_over s p) A.empty_strict)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
