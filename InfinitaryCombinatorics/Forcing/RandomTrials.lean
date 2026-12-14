import InfinitaryCombinatorics.Forcing.RandomSupport
import InfinitaryCombinatorics.Forcing.Projection

/-! A random row supplies a name with arbitrarily small prescribed
digit probabilities. It suffices to force that the chosen digit is
a successful trial. All trials in one row fail only on a null set. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon
open scoped ENNReal

variable {I : Type}

open Filter Topology

def success (i : I) (r k : ℕ) : Set (Sample I) :=
  {x | x i (Nat.pair r k) = true}

theorem success_meas (i : I) (r k : ℕ) : MeasurableSet[coord i] (success i r k) := by
  have m : Measurable (fun x : ℕ → Bool => x (Nat.pair r k)) := measurable_pi_apply _
  exact ⟨_,m (measurableSet_singleton true),rfl⟩

theorem coord_le (i : I) : coord i ≤ (inferInstance : MeasurableSpace (Sample I)) :=
  (show Measurable (fun x : Sample I => x i) from measurable_pi_apply _).comap_le

theorem row_prob (i : I) {s : Set (ℕ → Bool)} (ms : MeasurableSet s) :
    prob I ((fun x : Sample I => x i) ⁻¹' s) = law s := by
  have e : (prob I).map (fun x => x i) = law := Measure.infinitePi_map_eval (fun _ => law) i
  exact (Measure.map_apply (show Measurable (fun x : Sample I => x i) from
    measurable_pi_apply _) ms).symm.trans (congrArg (fun m : Measure _ => m s) e)

theorem success_prob (i : I) (r k : ℕ) :
    prob I (success i r k) = (1 / 2 : ℝ≥0∞) ^ (r+1) := by
  have m : Measurable (fun x : ℕ → Bool => x (Nat.pair r k)) := measurable_pi_apply _
  exact (row_prob i (m (measurableSet_singleton true))).trans (trial r k)

theorem trial_name (i : I) (r : ℕ → ℕ) :
    ∃ w : ℕ → ℕ → Algebra I, PartitionName w ∧
      ∀ n k, w n k ≤ value (prob I) (success i (r n) k) := by
  have all (n) : (⨆ k, value (prob I) (success i (r n) k)) = ⊤ := by
    have m (k) := coord_le i _ (success_meas i (r n) k)
    rw [← value_union m,← compl_eq_bot,← value_compl (MeasurableSet.iUnion m),
      value_bot (MeasurableSet.iUnion m).compl]
    have bad : MeasurableSet (dry (r n)) := by
      have e : dry (r n) = ⋂ k, {x | x (Nat.pair (r n) k) = false} := by
        ext x
        simp [dry]
      rw [e]
      refine MeasurableSet.iInter fun k => ?_
      have mk : Measurable (fun x : ℕ → Bool => x (Nat.pair (r n) k)) := measurable_pi_apply _
      exact mk (measurableSet_singleton false)
    refine measure_mono_null ?_ ((row_prob i bad).trans (dry_small (r n)))
    exact fun _ hx k => Bool.eq_false_iff.mpr fun h => hx (mem_iUnion.mpr ⟨k,h⟩)
  choose w le total dis using fun n => refine_cover _ (all n)
  exact ⟨w,⟨total,dis⟩,le⟩

theorem thin_rows (h : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, (∑' n, (h n : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (r n + 1)) < 1 := by
  obtain ⟨ε,pos,small⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero ℕ
  have cut (n : ℕ) : ∃ j : ℕ, (h n : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (j + 1) < ε n := by
    have lt : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
    have lim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt
    have conv : Tendsto (fun j : ℕ => (h n : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (j+1))
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.Tendsto.const_mul
        (a := (h n : ℝ≥0∞)) (lim.comp (tendsto_add_atTop_nat 1))
        (Or.inr (ENNReal.natCast_ne_top _))
    exact (conv.eventually (gt_mem_nhds (pos n))).exists
  choose r hr using cut
  exact ⟨r,(ENNReal.tsum_le_tsum (fun n => (hr n).le)).trans_lt small⟩

end Random.Product

end InfinitaryCombinatorics.Forcing
