import Formalizations.UniversalNull.DiagramPull
import Formalizations.UniversalNull.DiagramFactor

/-! Concatenation. Paths turning inside the first segment are
unchanged. At each later endpoint the common base carries every
earlier outer mark along precisely the same inclusion. -/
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

variable {J : Type u} {F : Routes J} (D : Diagram s G Q)
    {V : Diagram s F Q'} (b : DiagramBase V Q)

def Routes.stack (G : Routes I) (F : Routes J) : Routes (I ⊕ J) where
  items := Sum.elim G.items F.items
  main := Sum.elim G.main F.main
  seen
    | .inl e, .inl i => G.seen e i
    | .inl _, .inr _ => False
    | .inr _, .inl i => G.main i
    | .inr e, .inr i => F.seen e i
  prior
    | .inl i, .inl j => G.prior i j
    | .inl i, .inr _ => G.main i
    | .inr _, .inl _ => False
    | .inr i, .inr j => F.prior i j
  self := by rintro (i|j); exact G.self i; exact F.self j
  past := by
    rintro (i|u) (j|v) p
    · exact G.past p
    · exact p
    · exact False.elim p
    exact F.past p

def Diagram.stack : Diagram s (G.stack F) Q' where
  cut
    | .inl i => D.cut i
    | .inr j => V.cut j
  top
    | .inl i, p => (D.top i p).thenMap b.start
    | .inr j, p => V.top j p
  path
    | .inl e, .inl i, p => D.path e i p
    | .inl _, .inr _, p => False.elim p
    | .inr e, .inl i, p => (D.top i p).thenMap (b.a e)
    | .inr e, .inr j, p => V.path e j p
  leg
    | .inl i, .inl j, p => D.leg i j p
    | .inl i, .inr j, p => (D.top i p).thenMap (b.enter j)
    | .inr _, .inl _, p => False.elim p
    | .inr i, .inr j, p => V.leg i j p
  self := by rintro (i|j); exact D.self i; exact V.self j
  top_eq := by
    rintro (i|i) (j|j) p a d
    · exact congrArg (fun k => k.thenMap b.start) (D.top_eq i j p a d)
    · exact congrArg (D.top i a).thenMap (b.main j d)
    · exact False.elim p
    exact V.top_eq i j p a d
  path_eq := by
    rintro (e|e) (i|i) (j|j) p a d
    · exact D.path_eq e i j p a d
    · exact False.elim d
    · exact False.elim a
    · exact False.elim a
    · exact congrArg (fun k => k.thenMap (b.a e)) (D.top_eq i j p a d)
    · exact congrArg (D.top i a).thenMap (b.seen e j d)
    · exact False.elim p
    exact V.path_eq e i j p a d

theorem Diagram.stack_good (h : D.Good) (g : V.Good) (p : b.Strict) :
    (D.stack b).Good where
  charged := g.charged
  terminal := by rintro (i|i); exact h.terminal i; exact g.terminal i
  size := g.size
  small := by rintro (i|i); exact h.small i; exact g.small i
  main := by
    rintro (i|i) a
    · exact (h.main i a).trans p.main
    exact g.main i a
  seen := by
    rintro (e|e) (i|i) a
    · exact h.seen e i a
    · exact False.elim a
    · exact (h.main i a).trans (p.ends e)
    exact g.seen e i a

def Diagram.stackLeft (h : D.Good) (p : b.Strict) :
    DiagramMap D ((D.stack b).pull Sum.inl) where
  out := b.start
  mark i := CutMap.ident _
  main i a := (D.top i a).keep p.main
  seen e i a := (D.path e i a).self
  root := absolute_of_over h.charged b.start.inj (Classical.choice p.main)
  ends i := PathSquare.ident (h.terminal i).seed_inj

def Diagram.stackRight (g : V.Good) :
    DiagramMap V ((D.stack b).pull Sum.inr) := DiagramMap.ident V g

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
