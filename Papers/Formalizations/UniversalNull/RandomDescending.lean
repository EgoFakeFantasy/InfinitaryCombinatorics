import Formalizations.UniversalNull.NullPromise
import Formalizations.UniversalNull.JointTests

/-! Continuity from above for random names is needed only on a
countable family, modulo the residual filter on the lower algebra. -/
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
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem joint_mass {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : Extension μ M} {D : Set (Point M × Ω)} (h : JointSet v D) :
    ∀ᶠ x in residual (Point M), (fullProbability μ M).val x v = μ (fibre D x) := by
  obtain ⟨m,e⟩ := h
  change ∀ᶠ x in residual (Point M), (distribution μ M).p x (present μ M v) = _
  rw [e]
  exact (distribution μ M).mass _ m

theorem joint_antitone (v : ℕ → Extension μ M) (d : Antitone v) :
    ∃ E : ℕ → Set (Point M × Ω), Antitone E ∧ ∀ n, JointSet (v n) (E n) := by
  choose D m h using fun n => event_rep _ (present μ M (v n))
  have r (n) : JointSet (v n) (D n) := ⟨m n,(h n).symm⟩
  refine ⟨fun n => ⋂ j : Set.Iic n, D j.val,?_,fun n => ?_⟩
  · intro i j l x a
    exact mem_iInter.mpr fun k => mem_iInter.mp a ⟨k.val,k.property.trans l⟩
  have e : (⨅ j : Set.Iic n, v j.val) = v n :=
    le_antisymm (iInf_le (fun j : Set.Iic n => v j.val) ⟨n,mem_Iic.mpr le_rfl⟩)
      (le_iInf fun j => d j.property)
  exact e ▸ JointSet.all (fun j : Set.Iic n => r j.val)

theorem random_inf_mass (v : ℕ → Extension μ M) (d : Antitone v) :
    ∀ᶠ x in residual (Point M), (fullProbability μ M).val x (⨅ n, v n) =
      ⨅ n, (fullProbability μ M).val x (v n) := by
  obtain ⟨E,a,h⟩ := joint_antitone μ v d
  filter_upwards [joint_mass (JointSet.all h),eventually_countable_forall.mpr
    (fun n => joint_mass (h n))] with x k s
  rw [k]
  have t : fibre (⋂ n, E n) x = ⋂ n, fibre (E n) x := by
    ext z
    simp [fibre]
  rw [t]
  have m (n) : MeasurableSet (fibre (E n) x) := measurable_prodMk_left (h n).choose
  have ant : Antitone (fun n => fibre (E n) x) :=
    fun i j l _ hz => a l hz
  rw [ant.measure_iInter (fun n => (m n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact iInf_congr (fun n => (s n).symm)

theorem random_inf_pos (v : ℕ → Extension μ M) (d : Antitone v)
    (z : M) (nz : z ≠ ⊥) (r : ℝ≥0∞) (hr : 0 < r)
    (b : ∀ n x, x ∈ traceSet z → r ≤ (fullProbability μ M).val x (v n)) :
    (⨅ n, v n) ≠ ⊥ := by
  obtain ⟨x,hx,e⟩ := (dense_of_mem_residual (random_inf_mass μ v d)).inter_open_nonempty _
    (trace_open z) (point_of_pos nz)
  intro k
  have pos := hr.trans_le (le_iInf (fun n => b n x hx))
  rw [← e,k,((fullProbability μ M).property.charge x).1] at pos
  exact (lt_irrefl _) pos

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
