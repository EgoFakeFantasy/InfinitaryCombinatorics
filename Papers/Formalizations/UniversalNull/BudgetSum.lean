import Formalizations.UniversalNull.DiffuseBounds

/-! Leave room for a positive compact complement even after
removing one open level from each of countably many hulls. -/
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


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable {J : Type*} [Countable J] {e : J → ℕ}

theorem budget_sum : (∑' n, budget n) = 1 := by
  unfold budget
  rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

theorem budget_shift (j : ℕ) :
    (∑' n, budget (n + (j + 1))) = budget j := by
  have l (n) : budget (n + (j + 1)) = budget j * budget n := by
    unfold budget
    rw [← pow_add,show n + (j + 1) + 1 = j + 1 + (n + 1) by omega]
  simp_rw [l]
  rw [ENNReal.tsum_mul_left,budget_sum,mul_one]

theorem budget_zero_lt : budget 0 < 1 := by
  unfold budget
  rw [zero_add,pow_one,ENNReal.inv_lt_one]
  norm_num

theorem budget_half (f : Function.Injective e) :
    (∑' i, budget (e i + 1)) < 1 :=
  (ENNReal.tsum_comp_le_tsum_of_injective f (fun n => budget (n + 1))).trans_lt
    ((budget_shift 0).trans_lt budget_zero_lt)

theorem BoundedHull.valid (V : BoundedHull M) :
    ∀ᶠ x in residual (Point M), ∀ μ, V.bound.Reads x μ → ValidHull μ (V.shell.read x) := by
  filter_upwards [V.shell.decides,V.shell.valid] with x h k μ r
  refine ⟨fun j n => (r _ _).mp ?_,k.2⟩
  exact (trace_le _ _).mpr (V.fits j n _) ((h _ _ _).mpr rfl)

theorem ValidHull.level {V : ℕ → ℕ → Window} (v : ValidHull μ V) (j : ℕ) :
    μ (⋃ n, (V j n : Set Bits)) ≤ budget j := by
  have m : Monotone (fun n => (V j n : Set Bits)) := fun _ _ e => v.2 j e
  rw [m.measure_iUnion]
  exact iSup_le (v.1 j)

def removed (V : J → ℕ → ℕ → Window) (e : J → ℕ) : Set Bits :=
  ⋃ i, ⋃ n, (V i (e i + 1) n : Set Bits)

theorem removed_lt (V : J → ℕ → ℕ → Window) (g : ∀ i, ValidHull μ (V i))
    (f : Function.Injective e) : μ (removed V e) < 1 :=
  (measure_iUnion_le _).trans_lt
    ((ENNReal.tsum_le_tsum fun i => (g i).level (e i + 1)).trans_lt (budget_half f))

theorem prefix_in_window {W : Window} {x : Bits} (h : x ∈ W) :
    ∃ n, ∀ y, restrictBits n y = restrictBits n x → y ∈ W := by
  by_contra! g
  choose y a b using g
  have l : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with m u
    exact congrFun (a m).symm (⟨n,u⟩ : Fin m)
  obtain ⟨n,d⟩ := (l.eventually (W.isClopen.isOpen.eventually_mem h)).exists
  exact b n d

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
