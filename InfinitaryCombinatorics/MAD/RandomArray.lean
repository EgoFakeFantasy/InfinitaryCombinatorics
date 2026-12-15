import InfinitaryCombinatorics.Invariants.Null
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Independent trials for random-indestructible MAD extensions

Auxiliary argument for Brendle–Yatabe, Theorem 3.6.1: a countable
sequence of independent copies of the particular random real used by
this library has exactly the same null additivity bound. The reindexing
keeps the first coordinate of every coin, so no invariance under
arbitrary permutations of unequal marginals is used.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set MeasureTheory Cardinal SetIdeal Invariants Invariants.Cichon Filter Topology
open scoped ENNReal NNReal
noncomputable section


/-- One copy of the old probability space per trial. -/
abbrev Trials := ℕ → ℕ → Bool

def trialLaw : Measure Trials := Measure.infinitePi (fun _ : ℕ => law)

instance : IsProbabilityMeasure trialLaw := by unfold trialLaw; infer_instance

/-- Separate the old coin label into a trial index and a new coin label. -/
def splitCoins : ℕ ≃ ℕ × ℕ where
  toFun i := ((Nat.unpair (Nat.unpair i).2).1,
    Nat.pair (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).2)
  invFun p := Nat.pair (Nat.unpair p.2).1 (Nat.pair p.1 (Nat.unpair p.2).2)
  left_inv i := by simp
  right_inv p := by simp

theorem coin_eq (i : ℕ) : coin (splitCoins i).2 = coin i := by
  simp [coin,splitCoins]

/-- The product of the actual marginal laws, not a fair-coin substitute. -/
def trialMap : (ℕ → Bool) ≃ᵐ Trials :=
  (MeasurableEquiv.piCongrLeft (fun _ => Bool) splitCoins).trans
    (MeasurableEquiv.curry ℕ ℕ Bool)

theorem trials_preserved : MeasurePreserving trialMap law trialLaw := by
  have first := Measure.infinitePi_map_piCongrLeft (fun p : ℕ × ℕ => coin p.2) splitCoins
  simp only [coin_eq] at first
  have h₁ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Bool) splitCoins)
      law (Measure.infinitePi fun p : ℕ × ℕ => coin p.2) := ⟨by fun_prop,first⟩
  have h₂ : MeasurePreserving (MeasurableEquiv.curry ℕ ℕ Bool)
      (Measure.infinitePi fun p : ℕ × ℕ => coin p.2) trialLaw :=
    ⟨by fun_prop,Measure.infinitePi_map_curry (fun _ : ℕ => coin)⟩
  unfold trialMap
  rw [MeasurableEquiv.coe_trans]
  exact h₂.comp h₁

/-- Additivity is used on the whole sequence, not merely on the first
coordinate or on countably many old sets. -/
theorem trials_null {ι : Type} (small : #ι < additivity nullIdeal)
    {G : ι → Set Trials} (h : ∀ i, trialLaw (G i) = 0) :
    trialLaw (⋃ i, G i) = 0 := by
  have low (i : ι) : nullIdeal.Small (· ∈ trialMap ⁻¹' G i) := by
    have x := h i
    rw [← trials_preserved.map_eq,trialMap.map_apply] at x
    exact x
  have zero : law (⋃ i, trialMap ⁻¹' G i) = 0 :=
    (completeBelow_iff_add null_admissible _).mpr le_rfl small _ low
  rw [← trials_preserved.map_eq,trialMap.map_apply,preimage_iUnion]
  exact zero

/-- A set of positive product measure cannot avoid a sequence of
events whose probabilities are uniformly bounded below. -/
theorem small_trial {C : Set Trials} (hc : 0 < trialLaw C) {m : ℕ}
    {U : ℕ → Set (ℕ → Bool)} (op : ∀ n, IsOpen (U n))
    (outside : ∀ y ∈ C, ∀ n ≥ m, y n ∉ U n)
    {δ : ℝ≥0∞} (pos : 0 < δ) : ∃ n ≥ m, law (U n) < δ := by
  by_contra! bad
  have lt : (1:ℝ≥0∞) - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos.ne'
  have tend := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt
  obtain ⟨r,hr⟩ := (tend.eventually (gt_mem_nhds hc)).exists
  apply hr.not_ge
  let s := Finset.Ico m (m+r)
  have sub : C ⊆ Set.pi (s : Set ℕ) (fun i => (U i)ᶜ) := by
    intro y hy i hi
    exact outside y hy i (Finset.mem_Ico.mp hi).1
  refine (measure_mono sub).trans ?_
  unfold trialLaw
  rw [Measure.infinitePi_pi _ (fun i _ => (op i).measurableSet.compl)]
  calc
    _ ≤ ∏ _i ∈ s, ((1:ℝ≥0∞) - δ) := by
      apply Finset.prod_le_prod'
      intro i hi
      rw [prob_compl_eq_one_sub (op i).measurableSet]
      exact tsub_le_tsub_left (bad i (Finset.mem_Ico.mp hi).1) _
    _ = _ := by simp [s]

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
