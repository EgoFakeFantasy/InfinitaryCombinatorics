import Formalizations.UniversalNull.DiagramFactor

/-! A new mark with a whole diagram as child. The route stopping at
that mark ends after the outer list of the child. A route turning
further down is a child route preceded by the new mark. -/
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

variable {L : Type u} (P : CutMark s L) {V : Diagram s G (P.A Unit)}
    (b : DiagramBase V P.Y) (eq : b.start = P.turn)

def Routes.wrap (G : Routes I) (L : Type u) : Routes (Option I) where
  items
    | none => L
    | some i => G.items i
  main
    | none => True
    | some _ => False
  seen
    | _, none => True
    | none, some i => G.main i
    | some e, some i => G.seen e i
  prior
    | _, none => False
    | none, some _ => True
    | some i, some j => G.prior i j
  self := by rintro (⟨⟩|i); exact True.intro; exact G.self i
  past := by
    rintro (⟨⟩|i) (⟨⟩|j) h
    · exact True.intro
    · exact True.intro
    · exact False.elim h
    exact G.past h

def CutMark.wrap : Diagram s (G.wrap L) P.Y where
  cut
    | none => P
    | some i => V.cut i
  top
    | none, _ => Endpoint.ident _
    | some _, h => False.elim h
  path
    | none, none, _ => P.turn
    | none, some i, h => V.top i h
    | some e, none, _ => b.a e
    | some e, some i, h => V.path e i h
  leg
    | _, none, h => False.elim h
    | none, some i, _ => b.enter i
    | some i, some j, h => V.leg i j h
  self := by rintro (⟨⟩|i); rfl; exact V.self i
  top_eq := by
    rintro (⟨⟩|i) (⟨⟩|j) p a c
    · exact False.elim p
    · exact False.elim c
    · exact False.elim p
    exact False.elim c
  path_eq := by
    rintro (⟨⟩|e) (⟨⟩|i) (⟨⟩|j) p a c
    · exact False.elim p
    · exact (b.main j c).trans eq
    · exact False.elim p
    · exact V.top_eq i j p a c
    · exact False.elim p
    · exact b.seen e j c
    · exact False.elim p
    exact V.path_eq e i j p a c

theorem CutMark.wrap_good (g : V.Good) (h : b.Strict) (k : P.Small) :
    (P.wrap b eq).Good where
  charged := g.charged.restrict _ P.turn.inj
  terminal := by rintro (⟨⟩|i); exact g.charged; exact g.terminal i
  size := k.1
  small := by rintro (⟨⟩|i); exact k; exact g.small i
  main := by rintro (⟨⟩|i) a; exact Endpoint.strict_id _; exact False.elim a
  seen := by
    rintro (⟨⟩|e) (⟨⟩|i) a
    · exact P.turn_strict
    · exact g.main i a
    · exact h.ends e
    exact g.seen e i a

def CutMark.beforeBase : DiagramBase (P.wrap b eq) P.X where
  start := P.low
  enter
    | none => Endpoint.ident _
    | some i => P.low.thenMap (b.enter i)
  main := by rintro (⟨⟩|i) h; rfl; exact False.elim h
  seen := by
    rintro (⟨⟩|e) (⟨⟩|i) a
    · rfl
    · exact congrArg P.low.thenMap ((b.main i a).trans eq)
    · rfl
    exact congrArg P.low.thenMap (b.seen e i a)

theorem CutMark.before_strict (p : P.low.Strict) (h : b.Strict) :
    (P.beforeBase b eq).Strict where
  main := p
  ends := by
    rintro (⟨⟩|i)
    · exact p.trans P.turn_strict
    exact p.trans (h.ends i)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
