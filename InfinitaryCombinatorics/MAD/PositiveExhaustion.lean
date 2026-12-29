import InfinitaryCombinatorics.MAD.FSigmaDiagonal
import InfinitaryCombinatorics.MAD.CantorFinBW
import InfinitaryCombinatorics.Filters.Summable

/-!
# Positive pseudointersections for exhaustion ideals

For arbitrary Fσ ideals one finite blocker per stage suffices. For Exh(φ)
of a lower semicontinuous submeasure the converse holds: P⁺ forces a
uniform positive lower bound for φ on positive sets. No representation
theorem for analytic ideals is needed here.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Invariants
open scoped ENNReal NNReal

variable {J : SetIdeal ℕ}

theorem FSigma.positivePseudointersections (h : FSigma J) :
    PositivePseudointersections J := by
  intro A ha hp
  obtain ⟨F,hF⟩ := h.blockers
  choose t ht he using fun n => (hF _).mp (hp n) n
  refine ⟨⋃ n, (t n : Set ℕ), (hF _).mpr (fun n =>
    ⟨_,ht n,subset_iUnion (fun i => (t i : Set ℕ)) n⟩),fun i => ?_⟩
  apply ((finite_lt_nat i).biUnion (fun n _ => (t n).finite_toSet)).subset
  rintro x ⟨hx,hn⟩
  obtain ⟨n,hs⟩ := mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun hi => hn (ha hi (he n hs))),hs⟩

theorem FSigma.hereditaryCantorFinBW (h : FSigma J) (hj : Admissible J) :
    HereditaryCantorFinBW J :=
  positive_pseudointersections_hfinbw J hj h.positivePseudointersections

namespace IsSubmeasure
variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ)

/-- Almost containment in every tail of a summable family forces
exhaustion, even when the individual sets are positive. -/
theorem exh_of_almostSubset_tails (hl : LowerSC φ) {s : ℕ → Set ℕ}
    (hs : (∑' i, φ (s i)) ≠ ∞) {R : Set ℕ}
    (hr : ∀ n : ℕ, AlmostSubset R (⋃ i : ℕ, s (i+n))) :
    h.exh.Small (· ∈ R) := by
  intro ε he
  obtain ⟨n,hn⟩ := ((tendsto_order.mp
    (ENNReal.tendsto_sum_nat_add (fun i => φ (s i)) hs)).2 _ he).exists
  obtain ⟨m,hm⟩ := (hr n).bddAbove
  refine ⟨m+1,le_trans (h.mono ?_) ((h.countable_union hl (fun i => s (i+n))).trans hn.le)⟩
  rintro x ⟨hx,hx'⟩
  by_contra bad
  exact hx' (Nat.lt_succ_of_le (hm ⟨hx,bad⟩))

/-- The gap is for the given submeasure, without changing presentation. -/
theorem positive_gap_of_pPlus (hl : LowerSC φ) (hp : PositivePseudointersections h.exh) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : Set ℕ, Positive h.exh s → ε < φ s := by
  by_contra! bad
  obtain ⟨w,hw,hf⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose s hs he using fun i => bad (w i) (ENNReal.coe_pos.mpr (hw i))
  have hle : (fun i => φ (s i)) ≤ fun i => (w i : ℝ≥0∞) := he
  have hsum : (∑' i, φ (s i)) ≠ ∞ :=
    ((tsum_le_tsum hle).trans_lt (hf.trans ENNReal.one_lt_top)).ne
  let A (n : ℕ) := ⋃ i : ℕ, s (i+n)
  have ha : Antitone A := by
    apply antitone_nat_of_succ_le
    intro n x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i+1,by rwa [show i+1+n = i+(n+1) by omega]⟩
  have hA (n) : Positive h.exh (A n) := by
    intro small
    apply hs n
    exact h.exh.subset_small small (fun x hx => mem_iUnion.mpr ⟨0,by simpa using hx⟩)
  obtain ⟨R,hR,hr⟩ := hp A ha hA
  exact hR (h.exh_of_almostSubset_tails hl hsum hr)

/-- With a gap, *one* countable union of closed tail tests detects
smallness. Removing the initial segment does not change positivity. -/
theorem exh_fsigma_of_positive_gap (hl : LowerSC φ) {ε : ℝ≥0∞} (he : 0 < ε)
    (gap : ∀ s : Set ℕ, Positive h.exh s → ε < φ s) : FSigma h.exh := by
  refine ⟨fun m => {x | φ ({i | x i = true} \ Iio m) ≤ ε}, fun m => h.closed_tail hl m _, ?_⟩
  ext x
  rw [mem_iUnion]
  constructor
  · exact fun hx => hx ε he
  rintro ⟨n,hn⟩
  have tail : h.exh.Small (· ∈ ({i | x i = true} \ Iio n : Set ℕ)) :=
    of_not_not (fun hp => (gap _ hp).not_ge hn)
  exact h.exh.subset_small (h.exh.union_small (h.finite_exh (finite_lt_nat n)) tail)
    (fun i hi => (em (i < n)).elim Or.inl (fun l => Or.inr ⟨hi,l⟩))

theorem exh_fsigma_iff_positive_gap (hl : LowerSC φ) :
    FSigma h.exh ↔ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ s : Set ℕ, Positive h.exh s → ε < φ s := by
  refine ⟨fun hf => h.positive_gap_of_pPlus hl hf.positivePseudointersections, ?_⟩
  rintro ⟨ε,he,hg⟩
  exact h.exh_fsigma_of_positive_gap hl he hg

theorem exh_pPlus_iff_fsigma (hl : LowerSC φ) :
    PositivePseudointersections h.exh ↔ FSigma h.exh :=
  ⟨fun hp => (h.exh_fsigma_iff_positive_gap hl).mpr (h.positive_gap_of_pPlus hl hp),
    FSigma.positivePseudointersections⟩

end IsSubmeasure

theorem summable_fsigma (w : ℕ → ℝ≥0) : FSigma (summableIdeal w) :=
  (weight_submeasure w).fin_fsigma (weight_lsc w)

theorem summable_admissible (w : ℕ → ℝ≥0) (hw : (∑' i, (w i : ℝ≥0∞)) = ∞) :
    Admissible (summableIdeal w) :=
  ⟨(summable_proper w).mpr hw,fun i => by
    change weight w {i} ≠ ∞
    rw [weight_singleton]
    exact ENNReal.coe_ne_top⟩

theorem summable_hereditaryCantorFinBW (w : ℕ → ℝ≥0)
    (hw : (∑' i, (w i : ℝ≥0∞)) = ∞) : HereditaryCantorFinBW (summableIdeal w) :=
  (summable_fsigma w).hereditaryCantorFinBW (summable_admissible w hw)

end InfinitaryCombinatorics.SetIdeal
