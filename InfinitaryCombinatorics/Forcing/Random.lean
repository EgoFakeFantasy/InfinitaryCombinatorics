import InfinitaryCombinatorics.Forcing.FrechetKnaster
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.ENNReal.Inv

/-! Random forcing on a finite measure space. Conditions are actual
measurable sets ordered by inclusion. The completion identifies sets
equal modulo null sets. No separability of the measure space is needed
for the chain condition. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random
open MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

abbrev Poset (μ : Measure X) := {s : Set X // MeasurableSet s ∧ μ s ≠ 0}

instance nonempty (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty (Poset μ) :=
  ⟨⟨univ,MeasurableSet.univ,by simp⟩⟩

theorem compatible {p q : Poset μ} :
    Compatible p q ↔ μ (p.val ∩ q.val) ≠ 0 := by
  constructor
  · rintro ⟨r,rp,rq⟩ e
    exact r.property.2 (measure_mono_null (subset_inter rp rq) e)
  intro h
  exact ⟨⟨_,p.property.1.inter q.property.1,h⟩,inter_subset_left,inter_subset_right⟩

variable [IsFiniteMeasure μ]

/-- Every tail union has measure at least ε. By continuity from above
the limsup itself is a condition witnessing Fréchet-linkedness. -/
theorem linked {ε : ℝ≥0∞} (pos : 0 < ε) :
    FrechetLinked {p : Poset μ | ε ≤ μ p.val} := by
  intro p hp
  let t (k : ℕ) := ⋃ i ≥ k, (p i).val
  have meas (k) : MeasurableSet (t k) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (p i).property.1
  have anti : Antitone t := fun _ _ l _ hx => by
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,l.trans hi,mem⟩
  have large : ε ≤ μ (⋂ k, t k) := by
    rw [anti.measure_iInter (fun k => (meas k).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun k => (show ε ≤ μ (p k).val from hp k).trans
      (measure_mono fun _ hx => mem_iUnion₂.mpr ⟨k,le_rfl,hx⟩)
  refine ⟨⟨_,MeasurableSet.iInter meas,(pos.trans_le large).ne'⟩,fun q hq k => ?_⟩
  by_contra! none
  apply q.property.2
  have sub : q.val ⊆ ⋃ i ≥ k, q.val ∩ (p i).val := by
    intro x hx
    have hx' : x ∈ t k := mem_iInter.mp (hq hx) k
    obtain ⟨i,hi,mem⟩ := mem_iUnion₂.mp hx'
    exact mem_iUnion₂.mpr ⟨i,hi,hx,mem⟩
  exact measure_mono_null sub (measure_iUnion_null fun i => measure_iUnion_null fun hi =>
    Classical.byContradiction fun h => none i hi (compatible.mpr h))

theorem sigmaFrechet (μ : Measure X) [IsFiniteMeasure μ] : SigmaFrechetLinked (Poset μ) := by
  refine ⟨fun n => {p | (n : ℝ≥0∞)⁻¹ ≤ μ p.val},
    fun n => linked (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)),fun p => ?_⟩
  obtain ⟨n,h⟩ := ENNReal.exists_inv_nat_lt p.property.2
  exact ⟨n,h.le⟩

theorem ccc (μ : Measure X) [IsFiniteMeasure μ] : CCC (Poset μ) :=
  ((sigmaFrechet μ).knaster_at isRegular_aleph_one aleph0_lt_aleph_one).knaster.ccc

end Random

end InfinitaryCombinatorics.Forcing
