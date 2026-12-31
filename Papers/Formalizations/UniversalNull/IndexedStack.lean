import Formalizations.UniversalNull.DiagramIndex
import Formalizations.UniversalNull.CombinePetals

/-! Reindexing a concatenation component by component. The exact
identity of diagrams allows any previously constructed arrow to be
used at the new positions. -/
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

variable {J K : Type u} {F : Routes J} {H : Routes K}
    {V : Diagram s F Q} {V' : Diagram s F Q'} {Z : Diagram s H Q''}

variable {L : Type u} {M : Routes L}
    {P : Diagram s F R} {B : Diagram s M Q} (b : DiagramBase B R)
    (e : RouteMap G F) (f : RouteMap H M)

def RouteMap.stack : RouteMap (G.stack H) (F.stack M) where
  atMark := Sum.map e.atMark f.atMark
  items := by rintro (i|i); exact e.items i; exact f.items i
  main := by rintro (i|i); exact e.main i; exact f.main i
  seen := by
    rintro (i|i) (j|j) p
    · exact e.seen i j p
    · exact False.elim p
    · exact e.main j p
    exact f.seen i j p
  prior := by
    rintro (i|i) (j|j) p
    · exact e.prior i j p
    · exact e.main i p
    · exact False.elim p
    exact f.prior i j p

theorem Diagram.stack_along (P : Diagram s F R) :
    (P.stack b).along (e.stack f) = (P.along e).stack (b.along f) := by
  apply Diagram.ext
  · rintro (i|i) <;> rfl
  · rintro (i|i) p <;> rfl
  · rintro (i|i) (j|j) p
    · rfl
    · exact False.elim p
    · rfl
    rfl
  rintro (i|i) (j|j) p
  · rfl
  · rfl
  · exact False.elim p
  rfl

variable {V : Diagram s M Q} (d : DiagramBase V R)

theorem Diagram.stack_sub (P : Diagram s F R) (g : K → L) :
    (P.stack d).along ((RouteMap.ident F).stack (M.restriction g)) =
      P.stack (d.pull g) :=
  Diagram.stack_along d (RouteMap.ident F) (M.restriction g) P

def RouteMap.inl (G : Routes I) (F : Routes J) : RouteMap G (G.stack F) :=
  (G.stack F).restriction Sum.inl

def RouteMap.inr (G : Routes I) (F : Routes J) : RouteMap F (G.stack F) :=
  (G.stack F).restriction Sum.inr

theorem DiagramBase.along_strict (p : b.Strict) : (b.along f).Strict :=
  ⟨p.main,fun i => p.ends _⟩

theorem DiagramMap.along_extends {V' : Diagram s M Q'} {m : DiagramMap V V'} (p : m.Extends) :
    (m.along f).Extends :=
  ⟨p.top,fun i => p.ends (f.atMark i)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
