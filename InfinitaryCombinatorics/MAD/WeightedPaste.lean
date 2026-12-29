import InfinitaryCombinatorics.MAD.WeightRegion
import InfinitaryCombinatorics.MAD.PastedSeparation

/-!
# Detecting a missing row through an enlarged target

A Katětov map out of a code still detects almost inclusion if the
target is bounded by the intermediate width on the unmarked rows.
There is no condition on its behaviour on the other rows.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set Filter MADTheory

/-- Any target uniformly controlled on the low region reflects the code. -/
theorem reflect_on_region {s t : Set ℕ} {K : SetIdeal ℕ}
    (bound : PcfProject.Ideal.Le K (middle.localize (· ∈ region t)))
    (map : Katetov (ideal s) K) : AlmostSubset s t := by
  let g (j : ℕ) := bump j * allowance ∅ j
  let D (j : ℕ) := region t ∩ rows j
  have finD (j : ℕ) : (D j).Finite := (fin j).subset inter_subset_right
  have disD : Pairwise fun i j => Disjoint (D i) (D j) :=
    fun _ _ ne => (dis ne).mono inter_subset_right inter_subset_right
  have cut : Katetov (ideal s) (weightedWidth D g) := by
    have inc : Katetov K (middle.localize (· ∈ region t)) := ⟨id,fun _ h => bound _ h⟩
    have m := map.trans inc
    rw [middle,localize] at m
    exact m
  obtain ⟨k,_,test⟩ := (katetov_iff fin finD dis disD (pos s)
    (fun j => mul_pos (bump_pos j) (pos ∅ j))).mp cut
  obtain ⟨N,late⟩ := eventually_atTop.mp (bump_lim.eventually (eventually_ge_atTop k))
  refine almostSubset_iff_eventually.mpr ⟨N,fun j le mem => ?_⟩
  by_contra out
  have full : D j = rows j :=
    inter_eq_self_of_subset_right fun x m => (mem_region m).mpr out
  have gap : k * g j < scale (j+1) := by
    unfold g
    rw [show allowance ∅ j = scale j by simp [allowance],← mul_assoc,scale]
    exact Nat.mul_lt_mul_of_pos_right (bump_gap (late j le)) (scale_pos _)
  have h := test j
  rw [full] at h
  exact no_fit mem gap h

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
