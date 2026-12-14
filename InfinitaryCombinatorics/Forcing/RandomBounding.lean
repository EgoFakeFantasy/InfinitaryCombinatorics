import InfinitaryCombinatorics.Forcing.RandomValue
import InfinitaryCombinatorics.Forcing.BoundingValues
import Mathlib.Analysis.SpecificLimits.Basic

/-! Pointwise ground bounds for random names. For each coordinate take
a finite initial segment covering all but a prescribed error. Choose
the total error strictly below the given condition's measure. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random
open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

variable [IsFiniteMeasure μ]

theorem finite_cut (v : ℕ → Completion (Poset μ)) (total : (⨆ i, v i) = ⊤)
    {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ m s, MeasurableSet s ∧ μ s < ε ∧ value μ sᶜ ≤ event v (· ≤ m) := by
  choose a ha eq using fun i => representative (v i)
  have cover : value μ (⋃ i, a i) = ⊤ :=
    (value_union ha).trans ((iSup_congr eq).trans total)
  have null : μ (⋂ i, (a i)ᶜ) = 0 := by
    rw [← compl_iUnion,← value_bot (MeasurableSet.iUnion ha).compl,
      value_compl (MeasurableSet.iUnion ha),cover,compl_top]
  rw [measure_iInter_eq_iInf_measure_iInter_le
    (fun i => (ha i).compl.nullMeasurableSet) ⟨0,measure_ne_top μ _⟩] at null
  obtain ⟨m,hm⟩ := iInf_lt_iff.mp (null.trans_lt pos)
  refine ⟨m,_,MeasurableSet.iInter (fun i => MeasurableSet.iInter fun _ => (ha i).compl),hm,?_⟩
  have e : (⋂ i ≤ m, (a i)ᶜ)ᶜ = ⋃ i ≤ m, a i := by simp
  rw [e,value_union (fun i => MeasurableSet.iUnion fun _ => ha i)]
  refine iSup_le fun i => ?_
  by_cases hi : i ≤ m
  · simp [hi]
    exact le_iSup_of_le i (le_iSup_of_le hi (eq i).le)
  have empty : (⋃ _ : i ≤ m, a i) = ∅ := by simp [hi]
  rw [empty]
  exact ((value_bot MeasurableSet.empty).mpr measure_empty).le.trans bot_le

theorem bounding (μ : Measure X) [IsFiniteMeasure μ] :
    OmegaBounding (Completion (Poset μ)) := by
  intro v hv b hb
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ hb
  obtain ⟨ε,pos,small⟩ := ENNReal.exists_pos_sum_of_countable' p.property.2 ℕ
  choose f s meas err cut using fun n => finite_cut (v n) (hv.1 n) (pos n)
  have tiny : μ (⋃ n, s n) < μ p.val :=
    (measure_iUnion_le s).trans_lt ((ENNReal.tsum_le_tsum (fun n => (err n).le)).trans_lt small)
  have nz : μ (p.val \ ⋃ n, s n) ≠ 0 := by
    intro h
    have e := measure_diff_add_inter (μ := μ) p.val (MeasurableSet.iUnion meas)
    rw [h,zero_add] at e
    exact tiny.not_ge (e.ge.trans (measure_mono inter_subset_right))
  let q : Poset μ := ⟨_,p.property.1.diff (MeasurableSet.iUnion meas),nz⟩
  refine ⟨cone q,(cone_mono (show q ≤ p from diff_subset)).trans l,cone_pos q,f,fun n => ?_⟩
  exact (under (show q.val ⊆ (s n)ᶜ from fun _ h hx =>
    h.2 (mem_iUnion.mpr ⟨n,hx⟩))).trans (cut n)

theorem values (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ] :
    Nontrivial (Completion (Poset μ)) ∧
    BoundingValue PartitionName PartitionName (leStar (B := Completion (Poset μ))) boundingNumber ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion (Poset μ))) dominatingNumber := by
  letI : Nonempty (Poset μ) := ⟨⟨_,MeasurableSet.univ,NeZero.ne (μ univ)⟩⟩
  exact ⟨inferInstance,(bounding μ).bounding_value (ccc μ).completion,(bounding μ).dominating_value (ccc μ).completion⟩

end Random

end InfinitaryCombinatorics.Forcing
