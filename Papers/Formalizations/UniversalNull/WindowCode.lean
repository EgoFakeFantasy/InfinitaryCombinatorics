import Formalizations.UniversalNull.NullAlphabet
import Formalizations.UniversalNull.GroveDigits

/-! Open null hulls given by increasing clopen approximations. A level
uses a summable budget. The final covering code is a single clopen per
level, chosen by the sequence of digits. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {μ : Measure Bits}

def budget (j : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (j+1)

open Classical in
def chooseWindow (μ : Measure Bits) (j m : ℕ) : Window :=
  if μ (windowAt m : Set Bits) ≤ budget j then windowAt m else ⊥

theorem chooseWindow_small (μ : Measure Bits) (j m : ℕ) :
    μ (chooseWindow μ j m : Set Bits) ≤ budget j := by
  unfold chooseWindow
  split
  · assumption
  · change μ ∅ ≤ _
    simp

theorem chooseWindow_onto (j : ℕ) (W : Window) (h : μ (W : Set Bits) ≤ budget j) :
    ∃ m, chooseWindow μ j m = W := by
  obtain ⟨m,rfl⟩ := windowAt_surj W
  exact ⟨m,if_pos h⟩

structure NullHull (μ : Measure Bits) (M : Type u) [CompleteBooleanAlgebra M] where
  val : ℕ → ℕ → Window → M
  total : ∀ j n, (⨆ W, val j n W) = ⊤
  sep : ∀ j n W V, W ≠ V → val j n W ⊓ val j n V = ⊥
  small : ∀ j n W, val j n W ≠ ⊥ → μ (W : Set Bits) ≤ budget j
  inc : ∀ j n m, n ≤ m → ∀ W V, val j n W ⊓ val j m V ≠ ⊥ → W ≤ V

def NullHull.up (p : NullHull μ M) (f : CompleteLatticeHom M N) : NullHull μ N where
  val j n W := f (p.val j n W)
  total j n := by rw [← _root_.map_iSup,p.total,TopHomClass.map_top]
  sep j n W V e := by rw [← InfHomClass.map_inf,p.sep _ _ _ _ e,BotHomClass.map_bot]
  small j n W h := p.small j n W (by intro e; rw [e,BotHomClass.map_bot] at h; contradiction)
  inc j n m nm W V h := p.inc j n m nm W V (by
    intro e
    rw [← InfHomClass.map_inf,e,BotHomClass.map_bot] at h
    contradiction)

def NullHull.cover (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j n : ℕ) : N :=
  ⨆ W : Window, ⨆ m : ℕ, ⨆ _ : W ≤ chooseWindow μ j m, i (p.val j n W) ⊓ d.val j m

theorem NullHull.cover_term (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) (j n m : ℕ) (W : Window) (h : W ≤ chooseWindow μ j m) :
    i (p.val j n W) ⊓ d.val j m ≤ p.cover i d j n :=
  le_iSup_of_le W (le_iSup₂_of_le m h le_rfl)

theorem NullHull.cover_up (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    (a : CompleteLatticeHom M A) (b : CompleteLatticeHom N B) (f : CompleteLatticeHom A B)
    (comm : ∀ t, b (i t) = f (a t)) (j n : ℕ) :
    b (p.cover i d j n) = (p.up a).cover f (d.up b) j n := by
  simp only [cover,NullHull.up,Digits.up,_root_.map_iSup,InfHomClass.map_inf,comm]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
