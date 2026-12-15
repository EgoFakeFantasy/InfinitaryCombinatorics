import InfinitaryCombinatorics.Filters.Submeasure
import InfinitaryCombinatorics.Forcing.MadMillerTrace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Escaping a Miller trace while retaining positive exhaustive norm

The combinatorial step behind Brendle–Yatabe (2005), Lemma 3.6.2. We
work with an arbitrary lower semicontinuous submeasure. Given positive
support and one integer at each coordinate of each label, either a
single coordinate escapes to infinity on a positive set or all the
coordinates can be simultaneously bounded there modulo finite sets.
-/

namespace InfinitaryCombinatorics.Forcing.Random.MillerSeparation

open Set SetIdeal Invariants
open scoped ENNReal NNReal
noncomputable section


variable {φ : Set ℕ → ℝ≥0∞} (h : IsSubmeasure φ) (sc : LowerSC φ)
  {s : Set ℕ}

/-- The exact threshold formulation, including submeasures taking ∞. -/
theorem big_exh : Positive h.exh s ↔
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ m : ℕ, r < φ (s \ Iio m) := by
  change (¬ ∀ r : ℝ≥0∞, 0 < r → ∃ m : ℕ, φ (s \ Iio m) ≤ r) ↔ _
  push Not
  exact Iff.rfl

include sc in
theorem escaping {g : ℕ → ℕ} {r : ℝ≥0∞} (pos : 0 < r)
    (hbig : ∀ n m : ℕ, r < φ ((s ∩ {i | n ≤ g i}) \ Iio m)) :
    ∃ b ⊆ s, Positive h.exh b ∧ ∀ n : ℕ, {i ∈ b | g i < n}.Finite := by
  classical
  have packet (n : ℕ) : ∃ t ⊆ (s ∩ {i | n ≤ g i}) \ Iio n, t.Finite ∧ r < φ t := by
    by_contra! miss
    exact (hbig n n).not_ge (sc _ r miss)
  choose t sub fin high using packet
  refine ⟨⋃ n, t n,iUnion_subset fun n _ h => (sub n h).1.1,
    (big_exh h).mpr ⟨r,pos,fun m => (high m).trans_le (h.mono ?_)⟩,fun n => ?_⟩
  · exact fun i hi => ⟨mem_iUnion.mpr ⟨m,hi⟩,(sub m hi).2⟩
  · apply ((finite_Iio n).biUnion (fun k _ => fin k)).subset
    rintro i ⟨hi,lt⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hi
    have l : k < n := lt_of_le_of_lt (sub k hk).1.2 lt
    exact mem_iUnion₂.mpr ⟨k,l,hk⟩

include sc in
/-- No regularity of the assignment of integer labels is required. -/
theorem coordinate_dichotomy (pos : Positive h.exh s) (g : ℕ → ℕ → ℕ) :
    ∃ b ⊆ s, Positive h.exh b ∧
      ((∃ k : ℕ, ∀ n : ℕ, {i ∈ b | g k i < n}.Finite) ∨
       (∃ f : ℕ → ℕ, ∀ k : ℕ, {i ∈ b | f k ≤ g k i}.Finite)) := by
  classical
  by_cases diverge : ∃ k : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ n m : ℕ, δ < φ ((s ∩ {i | n ≤ g k i}) \ Iio m)
  · obtain ⟨k,δ,hδ,high⟩ := diverge
    obtain ⟨b,sub,p,lim⟩ := escaping h sc hδ high
    exact ⟨b,sub,p,Or.inl ⟨k,lim⟩⟩
  push Not at diverge
  obtain ⟨r,hr,high⟩ := (big_exh h).mp pos
  obtain ⟨δ,hδ,lo⟩ := ENNReal.exists_pos_sum_of_countable hr.ne' ℕ
  choose a m low using fun k => diverge k (δ k : ℝ≥0∞)
    (by exact_mod_cast hδ k)
  let bad (k : ℕ) := (s ∩ {i | a k ≤ g k i}) \ Iio (m k)
  let d := ⋃ k, bad k
  have small : φ d < r := (h.countable_union sc bad).trans_lt
    ((ENNReal.tsum_le_tsum fun k => low k).trans_lt lo)
  refine ⟨s \ d,diff_subset,?_,Or.inr ⟨a,fun k => (finite_Iio (m k)).subset ?_⟩⟩
  · intro neg
    have gap : 0 < r - φ d := tsub_pos_of_lt small
    obtain ⟨j,hj⟩ := neg _ gap
    have incl : s \ Iio j ⊆ d ∪ ((s \ d) \ Iio j) :=
      fun i hi => or_iff_not_imp_left.mpr fun no => ⟨⟨hi.1,no⟩,hi.2⟩
    apply (high j).not_ge
    refine (h.mono incl).trans ((h.union _ _).trans ?_)
    rw [add_comm]
    exact (add_le_add_left hj _).trans_eq (tsub_add_cancel_of_le small.le)
  · exact fun i hi => Classical.byContradiction fun no =>
      hi.1.2 (mem_iUnion.mpr ⟨k,⟨hi.1.1,hi.2⟩,no⟩)

end
end InfinitaryCombinatorics.Forcing.Random.MillerSeparation
