import InfinitaryCombinatorics.MAD.WeightSummableBounds

/-!
# The lower summable bound is strict in Katětov order

A map into a summable ideal sends all one-layer tests to uniformly
small pullbacks on a common tail. For reciprocal allowances this
would let one realize a large width ratio at a smaller allowance.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter
open scoped ENNReal NNReal

variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

theorem least_allowance (hc : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) (r : ℕ) :
    ∃ j, r * h j < (C j).ncard ∧ ∀ n, r * h n < (C n).ncard → h j ≤ h n := by
  classical
  obtain ⟨j,_,big⟩ := large_block hc pos ok r 0
  have ex : ∃ m : ℕ, ∃ n, h n = m ∧ r * h n < (C n).ncard := ⟨_,j,rfl,big⟩
  obtain ⟨i,eq,hi⟩ := Nat.find_spec ex
  exact ⟨i,hi,fun n hn => eq.trans_le (Nat.find_min' ex ⟨n,rfl,hn⟩)⟩

theorem tail_compl_small (hc : ∀ n, (C n).Finite) (pos : ∀ n, 0 < h n) (N : ℕ) :
    (weightedWidth C h).Small (· ∈ (⋃ i, C (i + N))ᶜ) := by
  obtain ⟨k,early⟩ := ((finite_Iio N).image fun n => (C n).ncard).bddAbove
  refine (small_iff hc _).mpr ⟨k,fun n => ?_⟩
  rcases lt_or_ge n N with lt|ge
  · exact (ncard_le_ncard inter_subset_right (hc n)).trans
      ((early (mem_image_of_mem _ (show n ∈ Iio N from lt))).trans
        (Nat.le_mul_of_pos_right _ (pos n)))
  have eq : (⋃ i, C (i + N))ᶜ ∩ C n = ∅ := by
    refine eq_empty_of_forall_notMem fun x m => m.1 (mem_iUnion.mpr ⟨n - N,?_⟩)
    rw [Nat.sub_add_cancel ge]
    exact m.2
  rw [eq]; simp

theorem uniform_mass_tail (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (pos : ∀ n, 0 < h n)
    {w : ℕ → ℝ≥0} {f : ℕ → ℕ} (map : KatetovMap (weightedWidth C h) (summableIdeal w) f)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ m : ℕ, ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) →
      weight w ((f ⁻¹' s) \ Iio m) ≤ ε := by
  obtain ⟨_,P,top,total⟩ := (katetovMap_summable_iff hc sep).mp map
  have half := ENNReal.half_pos he.ne'
  obtain ⟨N,tail⟩ := weight_tail_of_majorant w (fun n => f ⁻¹' C n) total half
  let B := ⋃ i, C (i + N)
  obtain ⟨m,early⟩ := summable_tail (map Bᶜ (tail_compl_small hc pos N)) half
  refine ⟨m,fun s unit => ?_⟩
  have late : weight w (f ⁻¹' s ∩ f ⁻¹' B) ≤ ε / 2 := by
    unfold B
    rw [preimage_iUnion]
    apply tail (f ⁻¹' s)
    intro n
    rw [← preimage_inter]
    exact (top n).2.2 _ inter_subset_right (unit n)
  have sub : (f ⁻¹' s) \ Iio m ⊆ ((f ⁻¹' Bᶜ) \ Iio m) ∪ (f ⁻¹' s ∩ f ⁻¹' B) := by
    intro x hx
    by_cases mem : f x ∈ B
    · exact Or.inr ⟨hx.1,mem⟩
    exact Or.inl ⟨mem,hx.2⟩
  exact ((weight_submeasure w).mono sub).trans (((weight_submeasure w).union _ _).trans
    ((add_le_add early late).trans_eq (ENNReal.add_halves ε)))

theorem half_cap (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (pos : ∀ n, 0 < h n)
    {j : ℕ} {s : Set ℕ} (sub : s ⊆ C j) (le : weight (rowRate C h) s ≤ 1 / 2) :
    s.ncard ≤ h j / 2 := by
  rw [rowRate_mass hc sep pos sub] at le
  have bound := (add_le_add le le).trans_eq (ENNReal.add_halves 1)
  rw [ENNReal.div_add_div_same,ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (pos j).ne')
    (ENNReal.natCast_ne_top _),one_mul,← Nat.cast_add,Nat.cast_le] at bound
  omega

/-- No growth or summability assumption on the ratios is needed here. -/
theorem not_katetov_rowRate (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) :
    ¬ Katetov (weightedWidth C h) (summableIdeal (rowRate C h)) := by
  rintro ⟨f,hf⟩
  obtain ⟨m,bound⟩ := uniform_mass_tail hc sep pos (w := rowRate C h) (f := f) hf
    (ENNReal.half_pos one_ne_zero)
  let E := ⋃ x ∈ Iio m, {j | x ∈ C j}
  have fin : E.Finite := (finite_Iio m).biUnion fun x _ =>
    MADTheory.locallyFinite_of_disjoint sep x
  obtain ⟨b,early⟩ := (fin.image (fun n => (C n).ncard)).bddAbove
  let r := b + 1
  obtain ⟨j,big,least⟩ := least_allowance hc pos ok r
  have out : j ∉ E := by
    intro mem
    have le : (C j).ncard ≤ b := early (mem_image_of_mem _ mem)
    exact (Nat.lt_succ_self b).not_ge
      ((Nat.le_mul_of_pos_right r (pos j)).trans (big.le.trans le))
  have test (s : Set ℕ) (unit : ∀ n, (s ∩ C n).ncard ≤ h n) :
      (f ⁻¹' s ∩ C j).ncard ≤ h j / 2 := by
    apply half_cap hc sep pos inter_subset_right
    exact ((weight_submeasure _).mono (show f ⁻¹' s ∩ C j ⊆ (f ⁻¹' s) \ Iio m from
      fun x hx => ⟨hx.1,fun low => out (mem_iUnion₂.mpr ⟨x,low,hx.2⟩)⟩)).trans (bound s unit)
  have room : (r + 1) * (h j / 2) < (C j).ncard := by
    apply lt_of_le_of_lt _ big
    calc
      _ ≤ (r * 2) * (h j / 2) := Nat.mul_le_mul_right _ (by unfold r; omega)
      _ ≤ r * h j := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨n,_,small,wide⟩ := size_test hc sep (hc j) (f := f) test
    (fun _ _ _ _ => Nat.zero_le _) room
  have le := (least n wide).trans small
  have := pos j
  omega

end InfinitaryCombinatorics.SetIdeal.weightedWidth
