import InfinitaryCombinatorics.Filters.Submeasure

/-! Weighted counting measures and their ideals of sets of finite weight. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal NNReal
noncomputable section

variable (w : ℕ → ℝ≥0)

def weight (s : Set ℕ) : ℝ≥0∞ := ∑' i, s.indicator (fun n => (w n : ℝ≥0∞)) i

theorem weight_singleton (i : ℕ) : weight w {i} = w i := by
  classical
  unfold weight
  rw [tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

theorem weight_submeasure : IsSubmeasure (weight w) where
  empty := by simp [weight]
  mono := by
    intro a b e
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases h : i ∈ a
    · rw [indicator_of_mem h,indicator_of_mem (e h)]
    · rw [indicator_of_notMem h]; exact zero_le
  union := by
    intro a b
    unfold weight
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases ha : i ∈ a
    · rw [indicator_of_mem (mem_union_left _ ha),indicator_of_mem ha]
      exact le_add_right le_rfl
    by_cases hb : i ∈ b
    · rw [indicator_of_mem (mem_union_right _ hb),indicator_of_mem hb]
      exact le_add_left le_rfl
    rw [indicator_of_notMem (show i ∉ a ∪ b from not_or.mpr ⟨ha,hb⟩)]
    exact zero_le
  singleton i := by rw [weight_singleton]; exact ENNReal.coe_ne_top

theorem weight_lsc : LowerSC (weight w) := by
  intro a r h
  let v (n) := (w n : ℝ≥0∞)
  rw [weight,ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  have hf : (a ∩ Iio n).Finite := (finite_lt_nat n).subset inter_subset_right
  have e : ∑ i ∈ Finset.range n, a.indicator v i =
      ∑ i ∈ Finset.range n, (a ∩ Iio n).indicator v i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : i ∈ a
    · rw [indicator_of_mem h,indicator_of_mem (show i ∈ a ∩ Iio n from ⟨h,Finset.mem_range.mp hi⟩)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show i ∉ a ∩ Iio n from fun e => h e.1)]
  exact e.le.trans ((ENNReal.sum_le_tsum _).trans (h _ inter_subset_left hf))

def summableIdeal := (weight_submeasure w).fin

theorem summable_small (s : Set ℕ) :
    (summableIdeal w).Small (· ∈ s) ↔ (∑' i, s.indicator (fun n => (w n : ℝ≥0∞)) i) ≠ ∞ := Iff.rfl

theorem summable_proper :
    (summableIdeal w).IsProper ↔ ∑' i, (w i : ℝ≥0∞) = ∞ := by
  change ¬ weight w Set.univ ≠ ∞ ↔ _
  simp [weight]

theorem summable_eq_exh : summableIdeal w = (weight_submeasure w).exh := by
  classical
  let h := weight_submeasure w
  apply PcfProject.Ideal.ext
  intro s
  refine ⟨fun hs => ?_,fun he => h.exh_fin (s := {i | s i}) he⟩
  let t (i : ℕ) : Set ℕ := if s i then {i} else ∅
  have hf (i) : (t i).Finite := by unfold t; split <;> simp
  have e (i) : weight w (t i) = ({i | s i} : Set ℕ).indicator
      (fun n => (w n : ℝ≥0∞)) i := by
    by_cases hi : s i
    · simp [t,hi,weight_singleton]
    · simp [t,hi,h.empty]
  have hn : (∑' i, weight w (t i)) ≠ ∞ := by
    simp only [e]
    exact hs
  apply h.exh.subset_small (h.sum_exh (weight_lsc w) t (fun i => h.finite_exh (hf i)) hn)
  intro i hi
  exact mem_iUnion.mpr ⟨i,by simp [t,hi]⟩

theorem summable_pIdeal : PIdeal (summableIdeal w) := by
  rw [summable_eq_exh]
  exact (weight_submeasure w).pIdeal_exh (weight_lsc w)

theorem summable_tall_iff :
    Tall (summableIdeal w) ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, ∀ i ≥ n, (w i : ℝ≥0∞) ≤ ε := by
  rw [summable_eq_exh,(weight_submeasure w).tall_exh_iff (weight_lsc w)]
  simp only [weight_singleton]

end
end InfinitaryCombinatorics.SetIdeal
