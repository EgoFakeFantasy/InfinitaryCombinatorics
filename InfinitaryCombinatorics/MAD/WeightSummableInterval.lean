import InfinitaryCombinatorics.MAD.WeightSummableUpper
import InfinitaryCombinatorics.Filters.Blass

/-!
# A strict interval between two tall summable ideals

On a partition into finite nonempty blocks the normalized length sum
characterizes inclusion in the upper summable ideal. Summable relative
allowances and diverging allowances give two strict Katětov comparisons.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter
open scoped ENNReal NNReal
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

theorem le_lengthRate_iff (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (cover : (⋃ n, C n) = univ)
    (len : ∀ n, 0 < (C n).ncard) :
    PcfProject.Ideal.Le (weightedWidth C h) (summableIdeal (lengthRate C)) ↔
      (∑' n, ((min (h n) (C n).ncard : ℕ) : ℝ≥0∞) / (C n).ncard) ≠ ∞ := by
  let b (n : ℕ) := min (h n) (C n).ncard
  constructor
  · intro le
    have map : KatetovMap (weightedWidth C h) (summableIdeal (lengthRate C)) id :=
      fun s hs => le _ hs
    obtain ⟨_,P,top,total⟩ := (katetovMap_summable_iff hc sep).mp map
    refine ne_top_of_le_ne_top total (tsum_le_tsum ?_)
    intro n
    obtain ⟨s,sub,_,card⟩ := exists_subset_ncard_eq (show b n ≤ (C n).ncard from min_le_right _ _)
    have bound := (top n).2.2 s sub (card.trans_le (min_le_left _ _))
    change weight (lengthRate C) s ≤ _ at bound
    rw [lengthRate,rowRate_mass hc sep len sub,card] at bound
    exact bound
  intro total p sm
  apply le_summable hc sep cover len (h := b) total p
  obtain ⟨k,cap⟩ := (small_iff hc {x | p x}).mp sm
  refine (small_iff hc {x | p x}).mpr ⟨k+1,fun n => ?_⟩
  unfold b
  rcases le_total (h n) (C n).ncard with le | le
  · rw [min_eq_left le]
    exact (cap n).trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
  rw [min_eq_right le]
  exact (ncard_le_ncard inter_subset_right (hc n)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

theorem length_tendsto (len : ∀ n, 0 < (C n).ncard)
    (total : (∑' n, (h n : ℝ≥0∞) / (C n).ncard) ≠ ∞) (lim : Tendsto h atTop atTop) :
    Tendsto (fun n => (C n).ncard) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ lim
  have small := (tendsto_order.mp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top total)).2 1 zero_lt_one
  refine small.mono fun n lt => ?_
  have le := (ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (len n).ne')
    (ENNReal.natCast_ne_top _)).mp lt.le
  rw [one_mul] at le
  exact Nat.cast_le.mp le

/-- The two forward maps are the identity. No map works in either
reverse direction, even without requiring finite fibers. -/
theorem strict_summable_bounds (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (cover : (⋃ n, C n) = univ)
    (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < (C n).ncard)
    (total : (∑' n, (h n : ℝ≥0∞) / (C n).ncard) ≠ ∞) (lim : Tendsto h atTop atTop) :
    Admissible (summableIdeal (rowRate C h)) ∧ Tall (summableIdeal (rowRate C h)) ∧
    Admissible (weightedWidth C h) ∧ Tall (weightedWidth C h) ∧
    Admissible (summableIdeal (lengthRate C)) ∧ Tall (summableIdeal (lengthRate C)) ∧
    KatetovBlass (summableIdeal (rowRate C h)) (weightedWidth C h) ∧
    ¬ Katetov (weightedWidth C h) (summableIdeal (rowRate C h)) ∧
    KatetovBlass (weightedWidth C h) (summableIdeal (lengthRate C)) ∧
    ¬ Katetov (summableIdeal (lengthRate C)) (weightedWidth C h) := by
  have lower := summable_le hc sep pos
  have upper := le_summable hc sep cover len total
  have hi := lengthRate_proper hc sep len
  have ok : (weightedWidth C h).IsProper := fun sm => hi (upper _ sm)
  have lo : (summableIdeal (rowRate C h)).IsProper := fun sm => ok (lower _ sm)
  exact ⟨⟨lo,fun i => summable_finite _ (finite_singleton i)⟩,rowRate_tall hc sep cover lim,
    admissible pos ok,tall hc (MADTheory.locallyFinite_of_disjoint sep) pos,
    ⟨hi,fun i => summable_finite _ (finite_singleton i)⟩,
    rowRate_tall hc sep cover (length_tendsto len total lim),
    ⟨id,fun _ hs => hs,fun _ hs => lower _ hs⟩,not_katetov_rowRate hc sep pos ok,
    ⟨id,fun _ hs => hs,fun _ hs => upper _ hs⟩,
    not_katetov_lengthRate hc sep cover pos len total⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth
