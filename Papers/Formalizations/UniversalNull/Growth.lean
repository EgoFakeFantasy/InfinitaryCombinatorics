import Formalizations.UniversalNull.FreshEscape

/-! A real coding an eventual upper bound for the test digits cannot
come from the lower algebra, even after passing to a stronger cut. -/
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

def Digits.jump (d : Digits Q) (y : ℕ → Q) :=
  ⨅ l : ℕ, ⨆ j ≥ l, ⨆ n, y (Nat.pair j n) ⊓ d.above j n

def Growth (d : Digits Q) (v : Q) (a : ℕ → Q) : Prop :=
  (∀ j, v ≤ ⨆ n, a (Nat.pair j n)) ∧ v ⊓ d.jump a = ⊥

theorem Digits.jump_up (i : CompleteLatticeHom Q R) (d : Digits Q) (y : ℕ → Q) :
    i (d.jump y) = (d.up i).jump (i ∘ y) := by
  simp only [jump,_root_.map_iInf,_root_.map_iSup,InfHomClass.map_inf,above_up,
    Function.comp_apply]

theorem Digits.jump_agree (d : Digits Q) (e : ∀ n, v ⊓ a n = v ⊓ b n) :
    v ⊓ d.jump a = v ⊓ d.jump b := by
  simp only [jump,inf_iInf,inf_iSup_eq,← inf_assoc,e]

theorem Growth.up {d : Digits Q} (e : Growth d v a) (i : CompleteLatticeHom Q R) :
    Growth (d.up i) (i v) (i ∘ a) := by
  constructor
  · intro j
    have h := OrderHomClass.mono i (e.1 j)
    rw [_root_.map_iSup] at h
    exact h
  have h := congrArg i e.2
  rw [InfHomClass.map_inf,Digits.jump_up,BotHomClass.map_bot] at h
  exact h

theorem CutMap.growth (m : CutMap P T) (f : Endpoint Q R)
    (k : ∀ y, f.map (o.map y) = w.map (m.arrow.y y))
    (e : Growth (P.testAt o) v a) : Growth (T.testAt w) (f.map v) (f.map ∘ a) := by
  rw [← m.testAt f k]
  exact e.up f.map

theorem growth_separation (e : Nonempty L) (d : Growth (P.testAt o) v a)
    (x : ℕ → P.X) {t : Q} (l : t ≤ v)
    (h : ∀ n, t ⊓ a n = t ⊓ (P.low.thenMap o).map (x n)) : t = ⊥ := by
  let i := (P.low.thenMap o).map
  let z := project i t
  let r (j n) := x (Nat.pair j n)
  have total (j) : z ≤ ⨆ n, r j n := by
    apply (project_le i).mpr
    rw [_root_.map_iSup]
    apply inf_eq_left.mp
    rw [inf_iSup_eq]
    conv_rhs => rw [← inf_eq_left.mpr (l.trans (d.1 j)),inf_iSup_eq]
    exact iSup_congr fun n => (h _).symm
  have hits : t ≤ (P.testAt o).jump (i ∘ x) := by
    refine le_iInf fun b => (le_map_project i t).trans ?_
    have f := OrderHomClass.mono o.map ((P.tests e).unbounded.test z r total b)
    simp only [_root_.map_iSup,InfHomClass.map_inf,Digits.above_up] at f
    exact f
  have y : t ⊓ (P.testAt o).jump a = t :=
    ((P.testAt o).jump_agree (b := i ∘ x) h).trans (inf_eq_left.mpr hits)
  exact bot_unique (y.ge.trans ((inf_le_inf_right _ l).trans_eq d.2))

theorem CutMark.growth_fresh (e : Nonempty L) (d : Growth (P.testAt o) v a) (x : ℕ → P.X) :
    sameBits (P.padded o v a) ((P.low.thenMap o).map ∘ x) = ⊥ :=
  CutMark.padded_fresh_of e x (fun l h => growth_separation e d x l h)

variable {i : I} {j : G.main i}

theorem Diagram.growth_fresh (e : Nonempty (G.items i))
    (d : Growth ((D.cut i).testAt (D.top i j)) v a) :
    D.Fresh i j ((D.cut i).padded (D.top i j) v a) := by
  intro R _ V m x
  have h (y) : m.out.map ((D.top i j).map y) =
      (V.top i j).map ((m.mark i).arrow.y y) := (m.main i j).comm y
  rw [(m.mark i).padded m.out h]
  exact CutMark.growth_fresh e ((m.mark i).growth m.out h d) x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
