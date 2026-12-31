import Formalizations.UniversalNull.FiniteIncidence
import Formalizations.UniversalNull.BudgetSum

/-! The complement of the first open approximation has a closed
graph over the Stone space. Its clopen intersections have measurable
mass as functions of the base point. -/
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

open ProbabilityTheory
variable (ρ : Measure Bool) [IsProbabilityMeasure ρ]

variable (H₀ : NullHull 0 M)

def NullHull.remainder (H₀ : NullHull 0 M) (w : Point M) : Set Bits :=
  {z | ∀ n W, w (H₀.val 0 n W) → z ∉ W}

theorem NullHull.remainder_closed (w : Point M) : IsClosed (H₀.remainder w) := by
  have r : H₀.remainder w =
      ⋂ n, ⋂ W : Window, ⋂ _ : w (H₀.val 0 n W), (W : Set Bits)ᶜ := by
    ext z; simp [remainder]
  rw [r]
  exact isClosed_iInter fun n => isClosed_iInter fun W =>
    isClosed_iInter fun _ => W.isClopen.isOpen.isClosed_compl

theorem NullHull.remainder_graph :
    IsClosed {z : Point M × Bits | z.2 ∈ H₀.remainder z.1} := by
  have r : {z : Point M × Bits | z.2 ∈ H₀.remainder z.1} =
      (⋃ n, ⋃ W : Window, traceSet (H₀.val 0 n W) ×ˢ (W : Set Bits))ᶜ := by
    ext z; simp [remainder,traceSet]
  rw [r]
  exact (isOpen_iUnion fun n => isOpen_iUnion fun W =>
    (trace_open _).prod W.isClopen.isOpen).isClosed_compl

def NullHull.mass (μ : Measure Bits) (H₀ : NullHull 0 M) (V : Window) (w : Point M) :=
  μ (H₀.remainder w ∩ (V : Set Bits))

theorem NullHull.mass_meas (μ : Measure Bits) [IsFiniteMeasure μ] (V : Window) :
    Measurable (H₀.mass μ V) :=
  measurable_measure_prodMk_left (ν := μ)
    (H₀.remainder_graph.measurableSet.inter (measurable_snd V.isClopen.isOpen.measurableSet))

theorem NullHull.remainder_pos [IsProbabilityMeasure μ]
    (h : ∀ᶠ x in residual (Point M), ValidHull μ (H₀.read x)) :
    ∀ᶠ x in residual (Point M), 0 < H₀.mass μ ⊤ x := by
  filter_upwards [h,H₀.decides] with w g k
  have z : H₀.remainder w = (⋃ n, (H₀.read w 0 n : Set Bits))ᶜ := by
    ext x
    simp only [remainder,k,mem_setOf_eq,mem_compl_iff,mem_iUnion,not_exists,
      SetLike.mem_coe,forall_eq']
  change 0 < μ (H₀.remainder w ∩ univ)
  rw [inter_univ,z,prob_compl_eq_one_sub (MeasurableSet.iUnion fun n =>
    (H₀.read w 0 n).isClopen.isOpen.measurableSet)]
  exact tsub_pos_of_lt ((g.level 0).trans_lt budget_zero_lt)

theorem NullHull.remainder_avoids (y : ℕ → M)
    (e : ∀ᶠ w in residual (Point M), pointName y w ∈ H₀.remainder w) :
    H₀.belongs y = ⊥ := by
  apply bot_unique
  apply (trace_residual_le _ _).mp
  filter_upwards [e,H₀.belongs_read y,H₀.decides] with w h k l r
  obtain ⟨n,p⟩ := mem_iUnion.mp (mem_iInter.mp (k.mp r) 0)
  exact (h n _ ((l _ _ _).mpr rfl) p).elim

theorem budget_tendsto : Tendsto budget atTop (𝓝 0) := by
  have l : (2⁻¹ : ℝ≥0∞) < 1 := by rw [ENNReal.inv_lt_one]; norm_num
  exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one l).comp (tendsto_add_atTop_nat 1)

theorem small_budget {x : ℝ≥0∞} (e : 0 < x) : ∃ j, budget j < x :=
  (budget_tendsto.eventually (gt_mem_nhds e)).exists

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
