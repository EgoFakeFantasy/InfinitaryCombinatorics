import Formalizations.UniversalNull.DiagramFactor
import Formalizations.UniversalNull.StrictCopy

/-! Enlarging the first cut of a whole petal, with all its descendant
paths. The orbit argument is used at the first cut. -/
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

structure Routes.First (G : Routes I) (i : I) : Prop where
  main : G.main i
  least : ∀ j, i ≠ j → G.prior i j

variable (D : Diagram s G Q) {i : I} (h : G.First i)

theorem Routes.First.seen (h : G.First i) (e) : G.seen e i := by
  by_cases k : i = e
  · subst e; exact G.self _
  exact G.past (h.least e k)

theorem Diagram.first_enter (j : I) :
    ∃ f : Endpoint (D.cut i).X (D.cut j).X,
      (∀ p, f.thenMap ((D.cut j).low.thenMap (D.top j p)) =
        (D.cut i).low.thenMap (D.top i h.main)) ∧
      ∀ e p, f.thenMap ((D.cut j).low.thenMap (D.path e j p)) =
        (D.cut i).low.thenMap (D.path e i (h.seen e)) := by
  by_cases k : i = j
  · subst j; exact ⟨Endpoint.ident _,fun _ => rfl,fun _ _ => rfl⟩
  let l := h.least j k
  exact ⟨(D.cut i).low.thenMap (D.leg i j l),
    fun p => congrArg (D.cut i).low.thenMap (D.top_eq i j l h.main p),
    fun e p => congrArg (D.cut i).low.thenMap (D.path_eq e i j l (h.seen e) p)⟩

def Diagram.firstBase : DiagramBase D (D.cut i).X where
  start := (D.cut i).low.thenMap (D.top i h.main)
  enter j := (D.first_enter h j).choose
  main j := (D.first_enter h j).choose_spec.1
  seen e j p := ((D.first_enter h j).choose_spec.2 e p).trans (by
    have a := (D.first_enter h e).choose_spec.2 e (G.self e)
    rw [D.self] at a
    exact a.symm)

theorem Diagram.first_end (e) :
    (D.firstBase h).a e = (D.cut i).low.thenMap (D.path e i (h.seen e)) := by
  have a := (D.first_enter h e).choose_spec.2 e (G.self e)
  rw [D.self] at a
  exact a

theorem CutMark.copy_end {L : Type u} (P : CutMark s L) (a : Endpoint P.Y Q)
    (q : a.Strict) :
    (P.low.leftAt (P.low.thenMap a)).Strict ∧ (P.low.rightAt (P.low.thenMap a)).Strict :=
  copy_endpoint P.act P.inj a.inj (Classical.choice q) (P.low.colsAt (P.low.thenMap a))

theorem Diagram.copy_factor (k : D.Good) : (D.firstBase h).Factor (D.cut i).low where
  main := ((D.cut i).copy_end (D.top i h.main) (k.main _ _)).1
  ends e := by
    rw [D.first_end]
    exact ((D.cut i).copy_end (D.path e i (h.seen e)) (k.seen e i (h.seen e))).1

theorem Diagram.copy_strict (k : D.Good) :
    ((D.firstBase h).right (D.cut i).low).Strict where
  main := ((D.cut i).copy_end (D.top i h.main) (k.main _ _)).2
  ends e := by
    rw [DiagramBase.right_end]
    change ((D.cut i).low.rightAt ((D.firstBase h).a e)).Strict
    rw [D.first_end]
    exact ((D.cut i).copy_end (D.path e i (h.seen e)) (k.seen e i (h.seen e))).2

theorem Diagram.copy_size (k : D.Good) :
    ((D.firstBase h).product (D.cut i).low).Good :=
  (D.firstBase h).product_good _ k (D.copy_factor h k) (k.small i).1

def Diagram.copyMap (k : D.Good) :
    DiagramMap D ((D.firstBase h).product (D.cut i).low) :=
  (D.firstBase h).productMap _ k (D.copy_factor h k)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
