import Formalizations.UniversalNull.OldInsertion

/-! Agreement on the whole common prefix. The lower map at the
first old mark determines all the entering maps by cancellation.
This avoids imposing a state on the gap below that mark. -/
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

theorem DiagramMap.fixes_first (m : DiagramMap D D') (b : DiagramBase D R)
    (c : DiagramBase D' R) {i} (h : G.First i)
    (a : (b.enter i).thenMap (m.mark i).x = c.enter i) : m.Fixes b c := by
  have e : (b.y i).thenMap (m.mark i).y = c.y i :=
    (congrArg (b.enter i).thenMap (m.mark i).lower).trans
      (congrArg (fun z => z.thenMap (D'.cut i).low) a)
  constructor
  · rw [← b.main i h.main,← c.main i h.main]
    have r : (D.top i h.main).thenMap m.out =
        (m.mark i).y.thenMap (D'.top i h.main) :=
      Endpoint.ext (m.main i h.main).comm
    exact (congrArg (b.y i).thenMap r).trans
      (congrArg (fun z => z.thenMap (D'.top i h.main)) e)
  intro j
  by_cases l : i = j
  · subst j; exact a
  let p := h.least j l
  rw [← b.leg i j p,← c.leg i j p]
  exact (congrArg (b.y i).thenMap (m.leg i j p)).trans
    (congrArg (fun z => z.thenMap (D'.leg i j p)) e)

variable {L J : Type u} {F : Routes J}

theorem Routes.wrap_first (G : Routes I) (L : Type u) (F : Routes J) :
    ((G.wrap L).stack F).First (.inl none) where
  main := True.intro
  least := by
    rintro ((⟨⟩|i)|i) h
    · exact False.elim (h rfl)
    · exact True.intro
    exact True.intro

variable (D : Diagram s ((G.wrap L).stack F) Q) [IsEmpty L]

theorem Diagram.insertOld_fixes (g : D.Good) :
    (D.insertOld g).Fixes D.here (D.insertFrom.pull Sum.inr) :=
  (D.insertOld g).fixes_first _ _ (G.wrap_first L F) rfl

theorem Diagram.insert_agree (g : D.Good) :
    D.here.start.thenMap (D.insertOld g).out =
      (D.focus.low.thenMap D.focus.turn).thenMap (D.insertChild g).out :=
  (D.insertOld_fixes g).top


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
