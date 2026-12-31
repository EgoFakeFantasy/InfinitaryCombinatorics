import Formalizations.UniversalNull.BitAgreement

/-! An escape is a point in the union of the listed hulls lying
outside the one null test at the cut. Any lower real is excluded
on the event of escape. These assertions are functorial. -/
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

variable {a b : ℕ → Q} {v : Q} {μ : Measure Bits}

variable {L : Type u} {P T : CutMark s L} {o : Endpoint P.Y Q} {w : Endpoint T.Y R}

def CutMark.atTop (P : CutMark s L) (o : Endpoint P.Y Q) (j : L) :=
  (P.list j).up (P.low.thenMap o).map

def CutMark.testAt (P : CutMark s L) (o : Endpoint P.Y Q) := P.digits.up o.map

def CutMark.Escape (P : CutMark s L) (o : Endpoint P.Y Q) (v : Q) (a : ℕ → Q) :=
  (v ≤ ⨆ j, (P.atTop o j).shell.belongs a) ∧
    ∀ j, v ⊓ (P.atTop o j).bound.limsup (P.testAt o) a = ⊥

theorem CutMark.rule (P : CutMark s L) (o : Endpoint P.Y Q) (x : ℕ → P.X) :
    (⨆ j, (P.atTop o j).shell.belongs ((P.low.thenMap o).map ∘ x)) ≤
      ⨆ j, (P.atTop o j).bound.limsup (P.testAt o) ((P.low.thenMap o).map ∘ x) := by
  have h := OrderHomClass.mono o.map (P.points x)
  rw [_root_.map_iSup o.map (fun j =>
    ((P.list j).bound.up P.lower).limsup P.digits (P.lower ∘ x))] at h
  simp only [WindowBound.limsup_up] at h
  exact le_trans (le_of_eq (by
    change _ = (P.low.thenMap o).map (⨆ j, (P.list j).shell.belongs x)
    simp only [CutMark.atTop,BoundedHull.up,_root_.map_iSup,NullHull.belongs_up])) h

theorem cut_separation (d : P.Escape o v a) (x : ℕ → P.X)
    {t : Q} (l : t ≤ v) (e : ∀ n, t ⊓ a n = t ⊓ (P.low.thenMap o).map (x n)) :
    t = ⊥ := by
  let b := (P.low.thenMap o).map ∘ x
  have h : ∀ n, t ⊓ a n = t ⊓ b n := e
  have k : t ≤ ⨆ j, (P.atTop o j).shell.belongs b := by
    apply inf_eq_left.mp
    have r : t ⊓ (⨆ i, (P.atTop o i).shell.belongs a) = t ⊓ (⨆ i, (P.atTop o i).shell.belongs b) := by
      rw [inf_iSup_eq,inf_iSup_eq]
      exact iSup_congr fun i => (P.atTop o i).shell.belongs_agree h
    exact r.symm.trans (inf_eq_left.mpr (l.trans d.1))
  have g := k.trans (P.rule o x)
  have z : t ⊓ (⨆ j, (P.atTop o j).bound.limsup (P.testAt o) b) ≤ ⊥ := by
    rw [inf_iSup_eq]
    refine iSup_le fun j => ?_
    rw [← (P.atTop o j).bound.limsup_agree h]
    exact (inf_le_inf_right _ l).trans_eq (d.2 j)
  exact bot_unique ((le_inf le_rfl g).trans z)

variable (m : CutMap P T) (f : Endpoint Q R)
    (k : ∀ y, f.map (o.map y) = w.map (m.arrow.y y))

include k in
theorem CutMap.atTop (j : L) : (P.atTop o j).up f.map = T.atTop w j := by
  unfold CutMark.atTop
  rw [← m.list j]
  apply BoundedHull.ext
  · intro i n V
    exact (k _).trans (congrArg w.map (m.comm _))
  intro i V
  exact (k _).trans (congrArg w.map (m.comm _))

include k in
theorem CutMap.testAt : (P.testAt o).up f.map = T.testAt w := by
  unfold CutMark.testAt
  rw [← m.code]
  exact Digits.ext fun _ _ => k _

include k in
theorem CutMap.escape (d : P.Escape o v a) : T.Escape w (f.map v) (f.map ∘ a) := by
  constructor
  · have e := OrderHomClass.mono f.map d.1
    rw [_root_.map_iSup] at e
    refine e.trans (iSup_mono fun j => ?_)
    rw [NullHull.belongs_up,← m.atTop f k j]
    exact le_rfl
  intro j
  have e := congrArg f.map (d.2 j)
  rw [InfHomClass.map_inf,WindowBound.limsup_up,m.testAt f k,BotHomClass.map_bot] at e
  rw [← m.atTop f k j]
  exact e


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
