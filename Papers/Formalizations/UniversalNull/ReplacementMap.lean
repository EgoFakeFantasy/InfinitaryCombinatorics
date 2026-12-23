import Formalizations.UniversalNull.FullInsertion

/-! A later arrow preserving the mark gives an arrow of replacement
diagrams. The main paths there are the old paths ending at the chosen
child. The paths ending at deeper children are unchanged as well. -/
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

theorem Endpoint.transfer {a a' : Endpoint R Q} {c c' : Endpoint W Q'}
    {i : Endpoint R W} {j : Endpoint Q Q'} (u : a' = a) (v : c' = c)
    (t : a.Lifts c i j) : a'.Lifts c' i j := u.symm ▸ v.symm ▸ t

theorem Diagram.replace_main (i) (p : H.main i) :
    E.replace.top (.inl i) p = E.path (.inr (.inl none)) (.inl i) p :=
  E.gap_end (G.wrap_first L F) E.later.here rfl (.inl none) i p

theorem Diagram.replace_end (e i) (p : H.main i) :
    E.replace.path (.inr e) (.inl i) p = E.path (.inr (.inl (some e))) (.inl i) p :=
  E.gap_end (G.wrap_first L F) E.later.here rfl (.inl (some e)) i p

variable {E} {V : Diagram s (H.stack ((G.wrap L).stack F)) Q'} (m : DiagramMap E V)

def DiagramMap.replace : DiagramMap E.replace V.replace where
  out := (m.mark (.inr (.inl none))).a
  mark
    | .inl i => m.mark (.inl i)
    | .inr i => m.mark (.inr (.inl (some i)))
  main := by
    rintro (i|i) p
    · exact Endpoint.transfer (E.replace_main i p) (V.replace_main i p)
        (m.seen (.inr (.inl none)) (.inl i) p)
    exact m.seen (.inr (.inl none)) (.inr (.inl (some i))) p
  seen := by
    rintro (e|e) (i|i) p
    · exact m.seen (.inl e) (.inl i) p
    · exact False.elim p
    · exact Endpoint.transfer (E.replace_end e i p) (V.replace_end e i p)
        (m.seen (.inr (.inl (some e))) (.inl i) p)
    exact m.seen (.inr (.inl (some e))) (.inr (.inl (some i))) p
  root := m.ends (.inr (.inl none))
  ends := by
    rintro (i|i)
    · exact m.ends (.inl i)
    exact m.ends (.inr (.inl (some i)))

theorem DiagramMap.replace_agrees :
    E.replaceBase.start.thenMap m.replace.out =
      (m.mark (.inr (.inl none))).x.thenMap V.replaceBase.start := by
  let k := m.mark (.inr (.inl none))
  exact (congrArg E.later.focus.low.thenMap k.turn).trans
    (congrArg (fun e => e.thenMap V.later.focus.turn) k.lower)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
