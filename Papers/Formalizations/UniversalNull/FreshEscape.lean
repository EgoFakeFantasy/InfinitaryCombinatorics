import Formalizations.UniversalNull.EscapingCut
import Formalizations.UniversalNull.FreshDigits

/-! Pad the escape name outside its condition using the same
unbounded digit sequence. The full name cannot agree, even locally,
with any lower real at the enlarged cut. -/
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

def CutMark.padded (P : CutMark s L) (o : Endpoint P.Y Q) (v : Q) (a : ℕ → Q) :=
  combineBits v a (P.testAt o).bin

theorem restrict_bits {t : Q} (l : t ≤ v) (d : ∀ n, v ⊓ a n = v ⊓ b n) (n : ℕ) :
    t ⊓ a n = t ⊓ b n := by
  rw [← inf_eq_left.mpr l,inf_assoc,inf_assoc,d]

theorem CutMark.padded_fresh_of (e : Nonempty L) (x : ℕ → P.X)
    (sep : ∀ {t : Q}, t ≤ v → (∀ n, t ⊓ a n = t ⊓ (P.low.thenMap o).map (x n)) → t = ⊥) :
    sameBits (P.padded o v a) ((P.low.thenMap o).map ∘ x) = ⊥ := by
  let b := (P.low.thenMap o).map ∘ x
  let t := sameBits (P.padded o v a) b
  have h : ∀ n, t ⊓ P.padded o v a n = t ⊓ b n := le_sameBits.mp (le_refl t)
  have y : t ⊓ v = ⊥ := by
    refine sep inf_le_right fun n => ?_
    exact (restrict_bits (t := t ⊓ v) inf_le_right
      (combineBits_yes v a (P.testAt o).bin) n).symm.trans
        (restrict_bits inf_le_left h n)
  have z : t ⊓ vᶜ = ⊥ := by
    have l : t ⊓ vᶜ ≤ sameBits (o.map ∘ P.digits.bin) (o.map ∘ P.lower ∘ x) := by
      refine le_sameBits.mpr fun n => ?_
      exact (restrict_bits (t := t ⊓ vᶜ) inf_le_right
        (combineBits_no v a (P.testAt o).bin) n).symm.trans (restrict_bits inf_le_left h n)
    exact bot_unique (l.trans_eq (P.digits.pushed_fresh (P.tests e).unbounded o.map x))
  change t = ⊥
  rw [← sup_inf_inf_compl (x := t) (y := v),y,z,sup_idem]

theorem CutMark.padded_fresh (e : Nonempty L) (d : P.Escape o v a) (x : ℕ → P.X) :
    sameBits (P.padded o v a) ((P.low.thenMap o).map ∘ x) = ⊥ :=
  CutMark.padded_fresh_of e x (fun l h => cut_separation d x l h)

theorem CutMap.padded (m : CutMap P T) (f : Endpoint Q R)
    (k : ∀ y, f.map (o.map y) = w.map (m.arrow.y y)) :
    f.map ∘ P.padded o v a = T.padded w (f.map v) (f.map ∘ a) := by
  rw [CutMark.padded,CutMark.padded,combineBits_map,Digits.bin_map,m.testAt f k]

variable {i : I} {j : G.main i}

def Diagram.Fresh (D : Diagram s G Q) (i : I) (j : G.main i) (a : ℕ → Q) :=
  ∀ {R : Type u} [CompleteBooleanAlgebra R] {V : Diagram s G R}
    (m : DiagramMap D V) (x : ℕ → (V.cut i).X),
    sameBits (m.out.map ∘ a) (((V.cut i).low.thenMap (V.top i j)).map ∘ x) = ⊥

theorem Diagram.escape_fresh (e : Nonempty (G.items i))
    (d : (D.cut i).Escape (D.top i j) v a) :
    D.Fresh i j ((D.cut i).padded (D.top i j) v a) := by
  intro R _ V m x
  have h (y) : m.out.map ((D.top i j).map y) =
      (V.top i j).map ((m.mark i).arrow.y y) := (m.main i j).comm y
  rw [(m.mark i).padded m.out h]
  exact CutMark.padded_fresh e ((m.mark i).escape m.out h d) x


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
