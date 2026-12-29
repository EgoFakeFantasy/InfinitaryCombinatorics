import InfinitaryCombinatorics.MAD.WeightCopies

/-!
# Almost inclusion as a spectrum of weighted finite blocks

Reserve one ratio at each level. Multiplying weights by a fixed factor
cannot move sufficiently late requests to the next level.
Smaller levels no longer have enough capacity for such a request.
This separates missing levels even under arbitrary Katětov maps.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter MADTheory

namespace Spectrum

def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+2) * scale n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact mul_pos (Nat.succ_pos _) ih

theorem scale_mono : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [scale]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < n+2) (scale_pos n)

open scoped Classical in
noncomputable def allowance (s : Set ℕ) (n : ℕ) : ℕ :=
  if n ∈ s then scale (n+1) else scale n

theorem lower (s : Set ℕ) (n : ℕ) : scale n ≤ allowance s n := by
  unfold allowance
  split
  · exact (scale_mono (Nat.lt_succ_self _)).le
  · exact le_rfl

theorem pos (s : Set ℕ) (n : ℕ) : 0 < allowance s n :=
  (scale_pos n).trans_le (lower s n)

theorem lim (s : Set ℕ) : Tendsto (allowance s) atTop atTop :=
  tendsto_atTop_mono (lower s) scale_mono.tendsto_atTop

theorem upper (s : Set ℕ) (n : ℕ) : allowance s n ≤ scale (n+1) := by
  unfold allowance
  split
  · exact le_rfl
  · exact (scale_mono (Nat.lt_succ_self _)).le

/-- All ideals use this one partition of ℕ. Only their weights vary. -/
def rows : ℕ → Set ℕ := rowBlocks (fun n => scale n * scale (n+1))

noncomputable def ideal (s : Set ℕ) := weightedWidth rows (allowance s)

theorem fin (n : ℕ) : (rows n).Finite := rowBlocks_finite _ _

theorem len (n : ℕ) : (rows n).ncard = scale n * scale (n+1) := rowBlocks_ncard _ _

theorem dis : Pairwise (fun i j => Disjoint (rows i) (rows j)) :=
  rowBlocks_disjoint (l := fun n => scale n * scale (n+1))
    fun n => mul_pos (scale_pos n) (scale_pos _)

theorem cover : (⋃ n, rows n) = univ :=
  rowBlocks_cover (l := fun n => scale n * scale (n+1))
    fun n => mul_pos (scale_pos n) (scale_pos _)

theorem properties (s : Set ℕ) : Admissible (ideal s) ∧ Tall (ideal s) ∧ FSigma (ideal s) := by
  refine ⟨admissible (pos s) ?_,tall fin (locallyFinite_of_disjoint dis) (pos s),
    fsigma _ _⟩
  apply (positive_iff fin univ).mpr
  intro r
  refine ⟨r+1,?_⟩
  rw [univ_inter,len]
  exact (Nat.mul_lt_mul_of_pos_right
    ((Nat.lt_succ_self r).trans_le (scale_mono.id_le _)) (pos s _)).trans_le
    (Nat.mul_le_mul_left _ (upper s _))

variable {s t : Set ℕ}

theorem le_of_almostSubset (sub : AlmostSubset s t) : PcfProject.Ideal.Le (ideal s) (ideal t) := by
  obtain ⟨N,tail⟩ := almostSubset_iff_eventually.mp sub
  intro S small
  obtain ⟨r,cap⟩ := (small_iff (h := allowance s) fin {i | S i}).mp small
  apply (small_iff (h := allowance t) fin {i | S i}).mpr
  obtain ⟨b,early⟩ := ((finite_Iio N).image fun n => (rows n).ncard).bddAbove
  refine ⟨max b r,fun n => ?_⟩
  rcases lt_or_ge n N with lt | late
  · have le := early (mem_image_of_mem _ (show n ∈ Iio N from lt))
    exact (ncard_le_ncard inter_subset_right (fin n)).trans
      ((le.trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_right _ (pos t _)))
  have inc : allowance s n ≤ allowance t n := by
    by_cases m : n ∈ s
    · simp [allowance,m,tail n late m]
    simpa only [allowance,ite_eq_right m] using lower t n
  exact (cap n).trans (Nat.mul_le_mul (le_max_right _ _) inc)

theorem no_fit {s : Set ℕ} {j t : ℕ} (mem : j ∈ s) (gap : t < scale (j+1)) :
    ¬ Fits rows (allowance s) 0 t (rows j).ncard := by
  intro h
  obtain ⟨i,_,small,hit⟩ := h (scale j) (scale_pos j)
    (by rw [len]; exact Nat.mul_lt_mul_of_pos_left gap (scale_pos _))
  have earlier : i < j := by
    rcases lt_trichotomy i j with lt | eq | gt
    · exact lt
    · subst i
      rw [show allowance s j = scale (j+1) by simp [allowance,mem]] at small
      exact (gap.not_ge small).elim
    exact (gap.not_ge (((scale_mono.monotone (Nat.succ_le_of_lt gt)).trans
      (lower s i)).trans small)).elim
  rw [len,mul_comm (scale i)] at hit
  exact hit.not_ge (Nat.mul_le_mul
    (scale_mono.monotone (Nat.succ_le_of_lt earlier)) (lower s i))

theorem almostSubset_of_katetov (map : Katetov (ideal s) (ideal t)) :
    AlmostSubset s t := by
  obtain ⟨k,_,test⟩ := (katetov_iff fin fin dis dis (pos s) (pos t)).mp map
  refine almostSubset_iff_eventually.mpr ⟨k,fun j late mem => ?_⟩
  by_contra out
  have gap : k * scale j < scale (j+1) := by
    rw [scale]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos j)
  have h := test j
  rw [show allowance t j = scale j by simp [allowance,out]] at h
  exact no_fit mem gap h

theorem comparisons (s t : Set ℕ) :
    (AlmostSubset s t ↔ PcfProject.Ideal.Le (ideal s) (ideal t)) ∧
    (AlmostSubset s t ↔ KatetovBlass (ideal s) (ideal t)) ∧
    (AlmostSubset s t ↔ Katetov (ideal s) (ideal t)) := by
  have kb (h : PcfProject.Ideal.Le (ideal s) (ideal t)) : KatetovBlass (ideal s) (ideal t) :=
    ⟨id,fun _ hs => hs,fun _ hs => h _ hs⟩
  exact ⟨⟨le_of_almostSubset,fun h => almostSubset_of_katetov (kb h).katetov⟩,
    ⟨fun h => kb (le_of_almostSubset h),fun h => almostSubset_of_katetov h.katetov⟩,
    ⟨fun h => (kb (le_of_almostSubset h)).katetov,almostSubset_of_katetov⟩⟩

end Spectrum
end InfinitaryCombinatorics.SetIdeal.weightedWidth
