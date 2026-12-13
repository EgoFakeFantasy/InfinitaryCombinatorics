import InfinitaryCombinatorics.Filters.Submeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Borel upper bounds in Cantor space. Sublevel sets are closed because
a violation is witnessed on finitely many positive coordinates. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter MeasureTheory
open scoped ENNReal

def codes (J : SetIdeal ℕ) : Set (ℕ → Bool) := {x | J.Small (fun i => x i = true)}

namespace IsSubmeasure

variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

include h in
theorem closed_tail (hl : LowerSC φ) (m : ℕ) (r : ℝ≥0∞) :
    IsClosed {x : ℕ → Bool | φ ({i | x i = true} \ Iio m) ≤ r} := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have e : ∃ t ⊆ {i | x i = true} \ Iio m, t.Finite ∧ ¬ φ t ≤ r := by
    by_contra hn
    exact hx (hl _ _ fun t ht hf => Classical.byContradiction fun h' => hn ⟨t,ht,hf,h'⟩)
  obtain ⟨t,ht,hf,hr⟩ := e
  let U (i : ℕ) := {y : ℕ → Bool | y i = true}
  have ho (i) : IsOpen (U i) := by
    have hc : Continuous (fun y : ℕ → Bool => y i) := continuous_apply i
    exact (isOpen_discrete ({true} : Set Bool)).preimage hc
  refine ⟨⋂ i ∈ hf.toFinset, U i,?_,isOpen_biInter_finset (fun i _ => ho i),?_⟩
  · intro y hy hle
    apply hr
    refine (h.mono (show t ⊆ {i | y i = true} \ Iio m from ?_)).trans hle
    intro i hi
    exact ⟨mem_iInter₂.mp hy i (hf.mem_toFinset.mpr hi),(ht hi).2⟩
  · exact mem_iInter₂.mpr fun i hi => (ht (hf.mem_toFinset.mp hi)).1

theorem fin_fsigma (hl : LowerSC φ) :
    ∃ F : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (F n)) ∧ codes h.fin = ⋃ n, F n := by
  refine ⟨fun n => {x | φ {i | x i = true} ≤ n},fun n => ?_,?_⟩
  · simpa using h.closed_tail hl 0 n
  · ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (show φ {i | x i = true} ≠ ∞ from hx)
      exact ⟨n,hn.le⟩
    · rintro ⟨n,hn⟩
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hn

theorem exh_fsigma_delta (hl : LowerSC φ) :
    ∃ F : ℕ → ℕ → Set (ℕ → Bool), (∀ k m, IsClosed (F k m)) ∧
      codes h.exh = ⋂ k, ⋃ m, F k m := by
  refine ⟨fun k m => {x | φ ({i | x i = true} \ Iio m) ≤ (k : ℝ≥0∞)⁻¹},
    fun k m => h.closed_tail hl m _,?_⟩
  ext x
  simp only [mem_iInter,mem_iUnion,mem_setOf_eq]
  constructor
  · intro hx k
    exact hx _ (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top k))
  · intro hx ε he
    obtain ⟨k,hk⟩ := ((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 ε he).exists
    obtain ⟨m,hm⟩ := hx k
    exact ⟨m,hm.trans hk.le⟩

theorem fin_borel (hl : LowerSC φ) : MeasurableSet (codes h.fin) := by
  obtain ⟨F,hF,e⟩ := h.fin_fsigma hl
  rw [e]
  exact MeasurableSet.iUnion fun n => (hF n).measurableSet

theorem exh_borel (hl : LowerSC φ) : MeasurableSet (codes h.exh) := by
  obtain ⟨F,hF,e⟩ := h.exh_fsigma_delta hl
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => (hF k n).measurableSet

theorem exh_analytic_pIdeal (hl : LowerSC φ) :
    AnalyticSet (codes h.exh) ∧ AnalyticSet ((codes h.exh)ᶜ) ∧ PIdeal h.exh := by
  letI : MetricSpace (ℕ → Bool) := TopologicalSpace.metrizableSpaceMetric (ℕ → Bool)
  haveI : CompleteSpace (ℕ → Bool) := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  haveI : PolishSpace (ℕ → Bool) := by constructor
  exact ⟨(h.exh_borel hl).analyticSet,(h.exh_borel hl).compl.analyticSet,h.pIdeal_exh hl⟩

end IsSubmeasure
end InfinitaryCombinatorics.SetIdeal
