import InfinitaryCombinatorics.Invariants.Ideal
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli

/-! A concrete atomless standard probability space for the null ideal.
Coordinate ⟨n,k⟩ has success probability 2^(-n-1), independently over
the entire array. Rows supply both a summable transversal and independent
trials of fixed positive probability. -/
namespace InfinitaryCombinatorics.Invariants.Cichon
open MeasureTheory Filter Topology Set Cardinal SetIdeal
open scoped ENNReal NNReal
noncomputable section

def chance (n : ℕ) : ℝ≥0 := (1/2 : ℝ≥0) ^ (n+1)
theorem chance_pos (n) : 0 < chance n := by unfold chance; positivity
theorem chance_le (n) : chance n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private def bias (n : ℕ) : unitInterval :=
  ⟨chance n, (chance n).coe_nonneg, by exact_mod_cast chance_le n⟩

def coin (i : ℕ) := ProbabilityTheory.bernoulliMeasure true false (bias (Nat.unpair i).1)
instance (i) : IsProbabilityMeasure (coin i) := by unfold coin; infer_instance

def law : Measure (ℕ → Bool) := Measure.infinitePi coin
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def nullIdeal : SetIdeal (ℕ → Bool) where
  Small s := law {x | s x} = 0
  empty_small := measure_empty
  subset_small h h' := measure_mono_null h' h
  union_small h h' := measure_union_null h h'

theorem null_proper : nullIdeal.IsProper := by
  change law univ ≠ 0
  rw [measure_univ]
  exact one_ne_zero

theorem row_probability (n k : ℕ) (b : Bool) :
    coin (Nat.pair n k) {b} = ↑(if b then chance n else 1 - chance n : ℝ≥0) := by
  unfold coin
  rw [Nat.unpair_pair, ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  have h : unitInterval.toNNReal (bias n) = chance n := rfl
  have hc : unitInterval.toNNReal (unitInterval.symm (bias n)) = 1 - chance n := by
    rw [← h, ← unitInterval.toNNReal_symm_add_toNNReal (bias n), add_tsub_cancel_right]
  cases b <;> simp [h, hc]

theorem trial (n k : ℕ) :
    law {x | x (Nat.pair n k) = true} = ((1/2 : ℝ≥0∞) ^ (n+1)) := by
  have h := Measure.infinitePi_pi coin (s := {Nat.pair n k}) (t := fun _ => {true})
    (fun _ _ => measurableSet_singleton _)
  rw [Finset.prod_singleton,row_probability] at h
  simpa [law,Set.pi,chance,ENNReal.inv_pow] using h

def strikes (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  {x | ∃ᶠ n in atTop, x (Nat.pair n (f n)) = true}

theorem strikes_small (f) : nullIdeal.Small (· ∈ strikes f) := by
  apply measure_setOfPred_frequently_eq_zero (μ := law)
  simp_rw [trial]
  rw [ENNReal.tsum_geometric_add_one]
  exact ENNReal.mul_ne_top (by finiteness)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (by norm_num)).ne')

def miss (n : ℕ) : ℝ≥0∞ := ↑(1 - chance n : ℝ≥0)

theorem miss_decay (n : ℕ) : Tendsto (fun m : ℕ => miss n ^ m) atTop (𝓝 0) := by
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  exact ENNReal.coe_lt_one_iff.mpr (tsub_lt_self zero_lt_one (chance_pos n))

theorem row_bound {s : Set (ℕ → Bool)} (n : ℕ) (F : Finset ℕ)
    (h : ∀ x ∈ s, ∀ k ∈ F, x (Nat.pair n k) = false) : law s ≤ miss n ^ F.card := by
  let e : ℕ ↪ ℕ := ⟨Nat.pair n,fun _ _ he => (Nat.pair_eq_pair.mp he).2⟩
  refine (measure_mono (μ := law) (t := Set.pi (↑(F.map e)) (fun _ => {false})) ?_).trans ?_
  · intro x hx i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
    exact h x hx k hk
  · unfold law
    rw [Measure.infinitePi_pi coin (fun _ _ => measurableSet_singleton _),Finset.prod_map]
    change (∏ k ∈ F, coin (Nat.pair n k) {false}) ≤ _
    simp [row_probability,miss]

def dry (n : ℕ) : Set (ℕ → Bool) := {x | ∀ k, x (Nat.pair n k) = false}

theorem dry_small (n) : nullIdeal.Small (· ∈ dry n) := by
  apply nonpos_iff_eq_zero.mp
  exact ge_of_tendsto' (miss_decay n) fun m => by
    simpa only [Finset.card_range] using!
      row_bound (s := dry n) n (Finset.range m) (fun _ hx k _ => hx k)

theorem null_admissible : Admissible nullIdeal := by
  refine ⟨null_proper,fun x => ?_⟩
  by_cases h : ∀ n, ∃ k, x (Nat.pair n k) = true
  · choose f hf using h
    apply nullIdeal.subset_small (strikes_small f)
    rintro y (rfl : y = x)
    exact (Eventually.of_forall hf).frequently
  · push Not at h
    obtain ⟨n,hn⟩ := h
    apply nullIdeal.subset_small (dry_small n)
    rintro y (rfl : y = x)
    exact fun k => Bool.eq_false_iff.mpr (hn k)

theorem aleph_one_le_add_null : ℵ₁ ≤ additivity nullIdeal := by
  apply (completeBelow_iff_add null_admissible _).mp
  intro ι hi s hs
  let : Countable ι := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp hi)
  exact measure_iUnion_null (μ := law) hs

end
end InfinitaryCombinatorics.Invariants.Cichon
