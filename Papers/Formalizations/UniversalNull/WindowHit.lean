import Formalizations.UniversalNull.WindowTruth
import Formalizations.UniversalNull.WindowCover

/-! The projected tests imply the exact Boolean inequality needed
for membership in one common null set. -/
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

def NullHull.approx (p : NullHull μ M) (x : ℕ → M) (j n : ℕ) :=
  ⨆ W, p.val j n W ⊓ inWindow x W

def NullHull.belongs (p : NullHull μ M) (x : ℕ → M) :=
  ⨅ j, ⨆ n, p.approx x j n

def windowHit (μ : Measure Bits) (d : Digits M) (x : ℕ → M) (j : ℕ) :=
  ⨆ m, d.val j m ⊓ inWindow x (chooseWindow μ j m)

def inNull (μ : Measure Bits) (d : Digits M) (x : ℕ → M) :=
  ⨅ l, ⨆ j ≥ l, windowHit μ d x j

theorem inNull_up (μ : Measure Bits) (d : Digits M) (i : CompleteLatticeHom M N) (x : ℕ → M) :
    i (inNull μ d x) = inNull μ (d.up i) (i ∘ x) := by
  simp only [inNull,windowHit,Digits.up,_root_.map_iInf,_root_.map_iSup,
    InfHomClass.map_inf,inWindow_up]

theorem NullHull.belongs_up (p : NullHull μ M) (i : CompleteLatticeHom M N) (x : ℕ → M) :
    i (p.belongs x) = (p.up i).belongs (i ∘ x) := by
  simp only [belongs,approx,up,_root_.map_iInf,_root_.map_iSup,
    InfHomClass.map_inf,inWindow_up]

theorem NullHull.use_term (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) (x : ℕ → M) (j n : ℕ) :
    i (p.approx x j n) ⊓ p.cover i d j n ≤ windowHit μ d (i ∘ x) j := by
  rw [approx,_root_.map_iSup,iSup_inf_eq]
  refine iSup_le fun W => ?_
  rw [InfHomClass.map_inf,inWindow_up,cover,inf_iSup_eq]
  refine iSup_le fun V => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun m => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun (e : V ≤ chooseWindow μ j m) => ?_
  by_cases eq : W = V
  · subst W
    exact le_iSup_of_le m (le_inf (inf_le_right.trans inf_le_right)
      ((inf_le_left.trans inf_le_right).trans (inWindow_mono _ e)))
  have b : i (p.val j n W) ⊓ i (p.val j n V) = ⊥ := by
    rw [← InfHomClass.map_inf,p.sep _ _ _ _ eq,BotHomClass.map_bot]
  exact ((inf_le_inf inf_le_left inf_le_left).trans_eq b).trans bot_le

theorem NullHull.covered (p : NullHull μ M) (i : CompleteLatticeHom M N)
    (d : Digits N) (h : Often i (p.cover i d)) (x : ℕ → M) :
    i (p.belongs x) ≤ inNull μ d (i ∘ x) :=
  h.hit (p.belongs x) (p.approx x) (fun j => iInf_le _ j)
    (windowHit μ d (i ∘ x)) (p.use_term i d x)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
