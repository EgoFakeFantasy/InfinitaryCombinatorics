import Formalizations.UniversalNull.WindowHit
import Formalizations.UniversalNull.StoneJoins

/-! The covering name denotes a Borel null set for every sequence
of digits. Its Boolean membership value agrees residually with actual
membership, for each real name. -/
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

def windowLimsup (μ : Measure Bits) (c : ℕ → ℕ) : Set Bits :=
  ⋂ l, ⋃ j ≥ l, (chooseWindow μ j (c j) : Set Bits)

theorem windowLimsup_meas (μ : Measure Bits) (c : ℕ → ℕ) :
    MeasurableSet (windowLimsup μ c) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (chooseWindow μ j (c j)).isClopen.isOpen.measurableSet

theorem budget_finite : (∑' j, budget j) ≠ ⊤ := by
  unfold budget
  rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num)) (by norm_num)

theorem windowLimsup_null (μ : Measure Bits) (c : ℕ → ℕ) : μ (windowLimsup μ c) = 0 := by
  have a := measure_limsup_atTop_eq_zero (μ := μ)
    (s := fun j => (chooseWindow μ j (c j) : Set Bits))
    (ne_top_of_le_ne_top budget_finite (ENNReal.tsum_le_tsum (fun j => chooseWindow_small μ j _)))
  rw [limsup_eq_iInf_iSup_of_nat] at a
  exact a

open Classical in
def Digits.read (d : Digits M) (w : Point M) (j : ℕ) :=
  if h : ∃ m, w (d.val j m) then h.choose else 0

theorem Digits.read_eq (d : Digits M) :
    ∀ᶠ w in residual (Point M), ∀ j m, w (d.val j m) ↔ d.read w j = m := by
  filter_upwards [eventually_countable_forall.mpr (fun j => stone_exists (d.val j))] with w h
  intro j m
  have e := (h j).mp (by rw [d.total]; simp)
  have k : w (d.val j (d.read w j)) := by rw [Digits.read,dif_pos e]; exact e.choose_spec
  refine ⟨fun a => ?_,fun b => b ▸ k⟩
  by_contra no
  have z : w (d.val j (d.read w j) ⊓ d.val j m) := by rw [InfHomClass.map_inf]; exact ⟨k,a⟩
  simp [d.sep _ _ _ no] at z

theorem windowHit_read (μ : Measure Bits) (d : Digits M) (x : ℕ → M) :
    ∀ᶠ w in residual (Point M), ∀ j, w (windowHit μ d x j) ↔
      pointName x w ∈ chooseWindow μ j (d.read w j) := by
  filter_upwards [d.read_eq,eventually_countable_forall.mpr (fun j => stone_exists
    (fun m => d.val j m ⊓ inWindow x (chooseWindow μ j m)))] with w h e
  intro j
  unfold windowHit
  rw [e j]
  have z (W : Window) : w (inWindow x W) ↔ pointName x w ∈ W :=
    Set.ext_iff.mp (trace_window x W) w
  simp only [InfHomClass.map_inf,inf_Prop_eq,h,z,exists_eq_left']

theorem inNull_read (μ : Measure Bits) (d : Digits M) (x : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (inNull μ d x) ↔
      pointName x w ∈ windowLimsup μ (d.read w) := by
  filter_upwards [windowHit_read μ d x,stone_limsup (windowHit μ d x)] with w h e
  unfold inNull windowLimsup
  simp only [e,h,mem_iInter,mem_iUnion,SetLike.mem_coe,exists_prop]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
