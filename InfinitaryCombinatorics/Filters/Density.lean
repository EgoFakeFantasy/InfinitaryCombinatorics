import InfinitaryCombinatorics.Filters.Submeasure

/-! The ideal of sets of asymptotic density zero. The empty initial
segment contributes zero. Use a supremum over all initial segments
before passing to the exhaustive ideal. -/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology
open scoped ENNReal
noncomputable section
open Classical in
def prefixSet (s : Set ℕ) (n : ℕ) := (Finset.range n).filter (· ∈ s)

@[simp] theorem mem_prefixSet {s : Set ℕ} {i n : ℕ} :
    i ∈ prefixSet s n ↔ i < n ∧ i ∈ s := by simp [prefixSet]

def prefixCount (s : Set ℕ) (n : ℕ) := (prefixSet s n).card

def ratio (s : Set ℕ) (n : ℕ) : ℝ≥0∞ := (prefixCount s n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹

def upperRatio (s : Set ℕ) := ⨆ n, ratio s n

theorem ratio_mono {s t : Set ℕ} (h : s ⊆ t) (n : ℕ) : ratio s n ≤ ratio t n := by
  classical
  have e : prefixCount s n ≤ prefixCount t n := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨he,hm⟩ := mem_prefixSet.mp hi
    exact mem_prefixSet.mpr ⟨he,h hm⟩
  exact mul_le_mul' (Nat.cast_le.mpr e) le_rfl

theorem ratio_union (s t : Set ℕ) (n : ℕ) : ratio (s ∪ t) n ≤ ratio s n + ratio t n := by
  classical
  have e : prefixCount (s ∪ t) n ≤ prefixCount s n + prefixCount t n := by
    unfold prefixCount
    rw [show prefixSet (s ∪ t) n = prefixSet s n ∪ prefixSet t n by
      ext; simp [and_or_left]]
    exact Finset.card_union_le _ _
  unfold ratio
  rw [← add_mul]
  exact mul_le_mul' (by exact_mod_cast e) le_rfl

theorem ratio_bound (s : Set ℕ) (n : ℕ) : ratio s n ≤ 1 := by
  have h : prefixCount s n ≤ n :=
    (Finset.card_le_card (show prefixSet s n ⊆ Finset.range n from fun _ e =>
      Finset.mem_range.mpr (mem_prefixSet.mp e).1)).trans_eq (Finset.card_range _)
  exact (mul_le_mul' (show (prefixCount s n : ℝ≥0∞) ≤ n by exact_mod_cast h) (le_refl (n : ℝ≥0∞)⁻¹)).trans
    (ENNReal.mul_inv_le_one _)

theorem ratio_empty (n : ℕ) : ratio ∅ n = 0 := by simp [ratio,prefixCount,prefixSet]

theorem upperRatio_submeasure : IsSubmeasure upperRatio where
  empty := by simp [upperRatio,ratio_empty]
  mono := fun _ _ h => iSup_mono (ratio_mono h)
  union s t := iSup_le fun n => (ratio_union s t n).trans
    (add_le_add (le_iSup (ratio s) n) (le_iSup (ratio t) n))
  singleton i := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le (ratio_bound _))

theorem upperRatio_lsc : LowerSC upperRatio := by
  classical
  intro s r hr
  refine iSup_le fun n => ?_
  have eq : ratio s n = ratio (s ∩ Iio n) n := by
    have h : prefixCount s n = prefixCount (s ∩ Iio n) n := by
      unfold prefixCount
      congr 1
      ext i
      simp [and_comm]
    unfold ratio
    rw [h]
  exact eq.le.trans ((le_iSup (ratio (s ∩ Iio n)) n).trans
    (hr _ inter_subset_left ((finite_lt_nat n).subset inter_subset_right)))

def densityZero := upperRatio_submeasure.exh

theorem prefix_bound (m n : ℕ) :
    ratio (Iio m) n ≤ (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ := by
  have h : prefixCount (Iio m) n ≤ m := by
    apply le_trans _ (Finset.card_range m).le
    exact Finset.card_le_card fun _ hi => Finset.mem_range.mpr (mem_prefixSet.mp hi).2
  exact mul_le_mul' (Nat.cast_le.mpr h) le_rfl

theorem densityZero_iff (s : Set ℕ) :
    densityZero.Small (· ∈ s) ↔ Tendsto (ratio s) atTop (𝓝 0) := by
  classical
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge zero_le ha).elim,fun ε he => ?_⟩
    obtain ⟨δ,hδ,l⟩ := exists_between he
    obtain ⟨m,hm⟩ := h (δ/2) (ENNReal.half_pos hδ.ne')
    have ht : Tendsto (fun n : ℕ => (m : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
        (a := (m : ℝ≥0∞)) (Or.inr (by simp))
    filter_upwards [(tendsto_order.mp ht).2 _ (ENNReal.half_pos hδ.ne')] with n hn
    have sub : s ⊆ Iio m ∪ (s \ Iio m) := fun i hi =>
      (em (i < m)).elim Or.inl fun e => Or.inr ⟨hi,e⟩
    have tail : ratio (s \ Iio m) n ≤ δ / 2 := (le_iSup (ratio (s \ Iio m)) n).trans hm
    exact ((ratio_mono sub n).trans ((ratio_union _ _ n).trans
      ((add_le_add ((prefix_bound m n).trans hn.le) tail).trans_eq (ENNReal.add_halves _)))).trans_lt l
  · intro h ε he
    obtain ⟨m,hm⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 _ he)
    refine ⟨m,iSup_le fun n => ?_⟩
    rcases le_or_gt m n with l|l
    · exact (ratio_mono (show s \ Iio m ⊆ s from diff_subset) n).trans (hm n l).le
    · have h0 : prefixCount (s \ Iio m) n = 0 := by
        unfold prefixCount
        rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
        intro i hi
        obtain ⟨h1,_,h2⟩ := mem_prefixSet.mp hi
        exact h2 (h1.trans l)
      change ratio (s \ Iio m) n ≤ ε
      rw [ratio,h0,Nat.cast_zero,zero_mul]; exact he.le

theorem densityZero_pIdeal : PIdeal densityZero :=
  upperRatio_submeasure.pIdeal_exh upperRatio_lsc

theorem densityZero_tall : Tall densityZero := by
  apply (upperRatio_submeasure.tall_exh_iff upperRatio_lsc).mpr
  intro ε he
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    ((tendsto_order.mp ENNReal.tendsto_inv_nat_nhds_zero).2 _ he)
  refine ⟨m,fun i hi => iSup_le fun n => ?_⟩
  rcases lt_or_ge i n with h|h
  · have e : prefixSet {i} n = {i} := by
      ext x
      simp only [mem_prefixSet,mem_singleton_iff,Finset.mem_singleton]
      exact ⟨And.right, fun hx => ⟨hx.symm ▸ h,hx⟩⟩
    simpa [ratio,prefixCount,e] using (hm n (hi.trans h.le)).le
  · have e : prefixSet {i} n = ∅ := by
      ext x
      simp [and_comm]
      rintro rfl
      exact h
    simp [ratio,prefixCount,e]

theorem densityZero_proper : densityZero.IsProper := by
  intro h
  have ht := (densityZero_iff Set.univ).mp h
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 zero_lt_one)
  have e : prefixCount Set.univ (n+1) = n+1 := by simp [prefixCount,prefixSet]
  have hh := hn (n+1) (Nat.le_succ _)
  rw [ratio,e,ENNReal.mul_inv_cancel (by simp) (by simp)] at hh
  exact lt_irrefl _ hh

end
end InfinitaryCombinatorics.SetIdeal
