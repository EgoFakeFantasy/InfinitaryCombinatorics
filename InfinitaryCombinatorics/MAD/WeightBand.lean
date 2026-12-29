import InfinitaryCombinatorics.MAD.WeightDensity
import InfinitaryCombinatorics.MAD.WeightEnvelope

/-!
# Small generators inside two bands of allowances

The intermediate allowance is unbounded relative to the lower one.
Every constant multiple of it is eventually below the upper allowance.
This leaves a gap in which a missed row can still be detected after
adjoining generators to the lower ideal.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set Filter MADTheory

def bump (n : ℕ) : ℕ := Nat.sqrt (n+1)

theorem bump_pos (n : ℕ) : 0 < bump n :=
  Nat.le_sqrt.mpr (show 1 * 1 ≤ n+1 by omega)

theorem bump_lim : Tendsto bump atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k*k,fun n le => ?_⟩
  exact Nat.le_sqrt.mpr (le.trans (Nat.le_succ _))

theorem bump_gap {k n : ℕ} (le : k ≤ bump n) : k * bump n < n+2 :=
  Nat.lt_succ_of_le ((Nat.mul_le_mul_right _ le).trans (Nat.sqrt_le _))

noncomputable def middle : SetIdeal ℕ :=
  weightedWidth rows (fun n => bump n * allowance ∅ n)

theorem dense_low : DenseSmall (ideal ∅) middle :=
  denseSmall_mul fin dis (pos ∅) bump bump_lim

theorem dense_high : DenseSmall (ideal univ) ceilingWidth :=
  denseSmall_mul fin dis (pos univ) (fun n => n+1)
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)

theorem le_middle : PcfProject.Ideal.Le (ideal ∅) middle := by
  intro S hs
  obtain ⟨r,cap⟩ := (small_iff (h := allowance ∅) fin {x | S x}).mp hs
  refine (small_iff (h := fun n => bump n * allowance ∅ n) fin {x | S x}).mpr
    ⟨r,fun n => ?_⟩
  exact (cap n).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (bump_pos n)))

theorem middle_le : PcfProject.Ideal.Le middle (ideal univ) := by
  intro S hs
  obtain ⟨r,cap⟩ := (small_iff (h := fun n => bump n * allowance ∅ n) fin {x | S x}).mp hs
  refine (small_iff (h := allowance univ) fin {x | S x}).mpr ⟨r,fun n => ?_⟩
  apply (cap n).trans
  apply Nat.mul_le_mul_left
  rw [show allowance univ n = scale (n+1) by simp [allowance],
    show allowance ∅ n = scale n by simp [allowance],scale]
  apply Nat.mul_le_mul_right
  simpa only [one_mul] using (bump_gap (k := 1) (bump_pos n)).le

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
