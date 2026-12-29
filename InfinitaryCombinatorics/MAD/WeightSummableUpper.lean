import InfinitaryCombinatorics.MAD.WeightSummableLower

/-!
# The upper summable bound is strict in Katětov order

A map from a summable ideal to weighted width must pull all sets of
sufficiently small mass back to one fixed width level. Far out, a
summable allowance-to-length ratio makes even enlarged one-layer
tests satisfy that mass bound. The necessary block size test then
contradicts minimality of the allowance at a prescribed ratio.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set
open scoped ENNReal NNReal

variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

theorem uniform_of_summable (hc : ∀ n, (C n).Finite) {w : ℕ → ℝ≥0} {f : ℕ → ℕ}
    (map : KatetovMap (summableIdeal w) (weightedWidth C h) f) :
    ∃ (k : ℕ) (ε : ℝ≥0∞), 0 < ε ∧ ∀ s : Set ℕ, weight w s ≤ ε →
      ∀ j, (f ⁻¹' s ∩ C j).ncard ≤ k * h j := by
  obtain ⟨b,hb,small⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  by_contra! fail
  choose s mass j big using fun k => fail k (b k) (ENNReal.coe_pos.mpr (hb k))
  have fin : weight w (⋃ i, s i) ≠ ∞ := by
    exact (((weight_submeasure w).countable_union (weight_lsc w) s).trans
      (tsum_le_tsum mass)).trans_lt (small.trans ENNReal.one_lt_top) |>.ne
  obtain ⟨k,bound⟩ := (small_iff hc _).mp (map (⋃ i, s i) fin)
  have inc : f ⁻¹' s k ∩ C (j k) ⊆ f ⁻¹' (⋃ i, s i) ∩ C (j k) :=
    fun _ m => ⟨mem_iUnion.mpr ⟨k,m.1⟩,m.2⟩
  exact (big k).not_ge ((ncard_le_ncard inc ((hc _).subset inter_subset_right)).trans
    (bound (j k)))

theorem not_katetov_lengthRate (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (cover : (⋃ n, C n) = univ)
    (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < (C n).ncard)
    (total : (∑' n, (h n : ℝ≥0∞) / (C n).ncard) ≠ ∞) :
    ¬ Katetov (summableIdeal (lengthRate C)) (weightedWidth C h) := by
  rintro ⟨f,hf⟩
  have ok : (weightedWidth C h).IsProper :=
    fun sm => lengthRate_proper hc sep len (le_summable hc sep cover len total _ sm)
  obtain ⟨k,ε,he,bound⟩ := uniform_of_summable hc (w := lengthRate C) (f := f) (h := h) hf
  obtain ⟨N,tail⟩ := weight_tail_of_majorant (lengthRate C) C (sum_scaled C total (k+1)) he
  let F := ⋃ i ∈ Iio N, C i
  have fin : F.Finite := (finite_Iio N).biUnion fun i _ => hc i
  obtain ⟨l,small⟩ := (small_iff hc _).mp (hf F (summable_finite _ fin))
  let r := k + l
  obtain ⟨j,big,least⟩ := least_allowance hc pos ok (r * (k+1))
  let B := f ⁻¹' F ∩ C j
  let A := C j \ B
  have fa : A.Finite := (hc j).sdiff
  have late (x) (hx : x ∈ A) (n) (hn : f x ∈ C n) : N ≤ n :=
    le_of_not_gt fun lt => hx.2 ⟨mem_iUnion₂.mpr ⟨n,lt,hn⟩,hx.1⟩
  have test (s : Set ℕ) (unit : ∀ n, (s ∩ C n).ncard ≤ (k+1) * h n) :
      (f ⁻¹' s ∩ A).ncard ≤ k * h j := by
    have mass : weight (lengthRate C) (s ∩ ⋃ i, C (i + N)) ≤ ε := by
      apply tail s
      intro n
      rw [lengthRate,rowRate_mass hc sep len (n := n) inter_subset_right]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (unit n)) _
    apply le_trans _ (bound _ mass j)
    refine ncard_le_ncard ?_ ((hc j).subset inter_subset_right)
    rintro x ⟨hs,hx⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show f x ∈ ⋃ n, C n by rw [cover]; trivial)
    refine ⟨⟨hs,mem_iUnion.mpr ⟨n - N,?_⟩⟩,hx.1⟩
    rw [Nat.sub_add_cancel (late x hx n hn)]
    exact hn
  have room : (r+1) * (k * h j) < A.ncard := by
    have eq : r * (k+1) = (r+1) * k + l := by
      rw [Nat.mul_succ,Nat.succ_mul]
      unfold r
      omega
    rw [eq,add_mul,mul_assoc] at big
    have coverB : (C j).ncard ≤ A.ncard + l * h j :=
      (ncard_le_ncard_sdiff_add_ncard (C j) B ((hc j).subset inter_subset_right)).trans
        (Nat.add_le_add_left (small j) _)
    have cut := big.trans_le coverB
    omega
  obtain ⟨n,_,low,wide⟩ := size_test hc sep fa (h := fun i => (k+1) * h i)
    (f := f) (r := r) test late room
  have le := least n (by rw [mul_assoc]; exact wide)
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (pos j)).not_ge
    ((Nat.mul_le_mul_left (k+1) le).trans low)

end InfinitaryCombinatorics.SetIdeal.weightedWidth
