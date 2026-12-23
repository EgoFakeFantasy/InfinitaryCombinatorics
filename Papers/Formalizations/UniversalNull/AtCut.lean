import Formalizations.UniversalNull.RetainedChild

/-! Split at the first outer mark. Everything lying later in the
diagram has a distinguished base, even at a nested endpoint. -/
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

def Diagram.front : Diagram s (G.wrap L) Q := D.pull Sum.inl
def Diagram.rest : Diagram s F Q := D.pull Sum.inr
def Diagram.focus : CutMark s L := D.cut (.inl none)
def Diagram.atTop : Endpoint D.focus.Y Q := D.top (.inl none) True.intro

def Diagram.afterBase : DiagramBase D.rest D.focus.Y where
  start := D.atTop
  enter i := D.leg (.inl none) (.inr i) True.intro
  main i p := D.top_eq (.inl none) (.inr i) True.intro True.intro p
  seen e i p := by
    have h := D.path_eq (.inr e) (.inl none) (.inr e) True.intro True.intro
      (((G.wrap L).stack F).self _)
    rw [D.self] at h
    exact (D.path_eq (.inr e) (.inl none) (.inr i) True.intro True.intro p).trans h.symm

theorem Diagram.after_end (e) :
    D.afterBase.a e = D.path (.inr e) (.inl none) True.intro := by
  have h := D.path_eq (.inr e) (.inl none) (.inr e) True.intro True.intro
    (((G.wrap L).stack F).self _)
  rw [D.self] at h
  exact h

theorem Diagram.after_strict (g : D.Good) : D.afterBase.Strict where
  main := g.main (.inl none) True.intro
  ends e := by rw [D.after_end]; exact g.seen _ _ _

theorem Diagram.front_good (g : D.Good) : D.front.Good := g.pull Sum.inl
theorem Diagram.rest_good (g : D.Good) : D.rest.Good := g.pull Sum.inr

def Diagram.here : DiagramBase D D.focus.X where
  start := D.focus.low.thenMap D.atTop
  enter
    | .inl none => Endpoint.ident _
    | .inl (some i) => D.focus.low.thenMap (D.front.childBase.enter i)
    | .inr i => D.focus.low.thenMap (D.afterBase.enter i)
  main := by
    rintro ((⟨⟩|i)|i) h
    · rfl
    · exact False.elim h
    exact congrArg D.focus.low.thenMap (D.afterBase.main i h)
  seen := by
    rintro ((⟨⟩|e)|e) ((⟨⟩|i)|i) h
    · exact congrArg D.focus.low.thenMap (D.front.self none)
    · exact congrArg D.focus.low.thenMap (D.front.childBase.main i h)
    · exact False.elim h
    · exact congrArg D.focus.low.thenMap (D.front.child_end e).symm
    · exact congrArg D.focus.low.thenMap (D.front.childBase.seen e i h)
    · exact False.elim h
    · exact congrArg D.focus.low.thenMap (D.after_end e).symm
    · exact False.elim h
    exact congrArg D.focus.low.thenMap (D.afterBase.seen e i h)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
