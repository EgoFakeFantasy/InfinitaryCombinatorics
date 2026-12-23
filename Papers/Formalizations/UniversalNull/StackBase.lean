import Formalizations.UniversalNull.DiagramStack

/-! A base below the first segment continues through the second one.
A fixed first segment may in particular precede a common product. -/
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

variable {D} (r : DiagramBase D R)

def DiagramBase.stack : DiagramBase (D.stack b) R where
  start := r.start.thenMap b.start
  enter
    | .inl i => r.enter i
    | .inr j => r.start.thenMap (b.enter j)
  main := by
    rintro (i|j) p
    · exact congrArg (fun k => k.thenMap b.start) (r.main i p)
    exact congrArg r.start.thenMap (b.main j p)
  seen := by
    rintro (e|e) (i|j) p
    · exact r.seen e i p
    · exact False.elim p
    · exact congrArg (fun k => k.thenMap (b.a e)) (r.main i p)
    exact congrArg r.start.thenMap (b.seen e j p)

theorem DiagramBase.stack_strict (m : r.Strict) (n : b.Strict) :
    (b.stack r).Strict where
  main := m.main.trans n.main
  ends := by
    rintro (i|j)
    · exact m.ends i
    exact m.main.trans (n.ends j)

def DiagramBase.change {X : Type u} [CompleteBooleanAlgebra X] (f : Endpoint X R) :
    DiagramBase D X where
  start := f.thenMap r.start
  enter i := f.thenMap (r.enter i)
  main i p := congrArg f.thenMap (r.main i p)
  seen e i p := congrArg f.thenMap (r.seen e i p)

theorem DiagramBase.change_strict {X : Type u} [CompleteBooleanAlgebra X] (f : Endpoint X R)
    (k : f.Strict) (n : r.Strict) : (r.change f).Strict :=
  ⟨k.trans n.main,fun i => k.trans (n.ends i)⟩

variable {V' : Diagram s F Q''} {b} {b' : DiagramBase V' Q}

structure DiagramMap.Fixes (m : DiagramMap V V') (b : DiagramBase V Q)
    (b' : DiagramBase V' Q) : Prop where
  top : b.start.thenMap m.out = b'.start
  mark : ∀ i, (b.enter i).thenMap (m.mark i).x = b'.enter i

theorem DiagramMap.Fixes.path {m : DiagramMap V V'} (k : m.Fixes b b') (e) :
    (b.a e).thenMap (m.mark e).a = b'.a e := by
  apply Endpoint.ext
  intro x
  have q : (m.mark e).base ((b.enter e).map x) = (b'.enter e).map x :=
    congrArg (fun f => f.map x) (k.mark e)
  change (m.mark e).arrow.pos Unit ((V.cut e).frame.ground Unit
    ((V.cut e).lower ((b.enter e).map x))) = _
  rw [(m.mark e).arrow.ground,(m.mark e).comm,q]
  rfl

structure DiagramMap.Extends (m : DiagramMap V V') : Prop where
  top : m.out.Strict
  ends : ∀ i, (m.mark i).a.Strict

def DiagramMap.prepend (m : DiagramMap V V') (k : m.Fixes b b') (t : m.Extends)
    (h : D.Good) : DiagramMap (D.stack b) (D.stack b') where
  out := m.out
  mark
    | .inl i => CutMap.ident _
    | .inr j => m.mark j
  main := by
    rintro (i|j) p
    · exact PathSquare.keep ((D.top i p).thenMap b.start).inj m.out.inj (Classical.choice t.top)
        (fun x => congrArg (fun z => z.map ((D.top i p).map x)) k.top)
    exact m.main j p
  seen := by
    rintro (e|e) (i|j) p
    · exact (D.path e i p).self
    · exact False.elim p
    · exact PathSquare.keep ((D.top i p).thenMap (b.a e)).inj (m.mark e).a.inj
        (Classical.choice (t.ends e))
        (fun x => congrArg (fun z => z.map ((D.top i p).map x)) (k.path e))
    exact m.seen e j p
  root := m.root
  ends := by
    rintro (i|j)
    · exact PathSquare.ident (h.terminal i).seed_inj
    exact m.ends j

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
