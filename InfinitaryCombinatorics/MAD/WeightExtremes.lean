import InfinitaryCombinatorics.MAD.WeightFibres
import InfinitaryCombinatorics.MAD.WeightJump

/-!
# An infinite marked source excludes every base target

At a marked row only the two adjacent rows and the row itself can
absorb an appreciable fraction of the supply. The present and following
rows have large enough allowances for the diagonal bound. On the
preceding row a count of the large fibres bounds the loss by half the
supply plus a bounded number of layers.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set MADTheory

private theorem four_parts {D : Set ℕ} (fin : D.Finite) (f : ℕ → ℕ)
    (X Y Z : Set ℕ) :
    D.ncard ≤ (f ⁻¹' X ∩ D).ncard + (f ⁻¹' Y ∩ D).ncard + (f ⁻¹' Z ∩ D).ncard +
      (D \ f ⁻¹' (X ∪ Y ∪ Z)).ncard := by
  have sub : D ⊆ (f ⁻¹' X ∩ D) ∪ (f ⁻¹' Y ∩ D) ∪ (f ⁻¹' Z ∩ D) ∪
      (D \ f ⁻¹' (X ∪ Y ∪ Z)) := by
    intro x m
    by_cases out : f x ∈ X ∪ Y ∪ Z
    · rcases out with (l | c) | r
      · exact Or.inl (Or.inl (Or.inl ⟨l,m⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨c,m⟩))
      exact Or.inl (Or.inr ⟨r,m⟩)
    exact Or.inr ⟨m,out⟩
  refine (ncard_le_ncard sub ?_).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add ((ncard_union_le _ _).trans
      (Nat.add_le_add (ncard_union_le _ _) le_rfl)) le_rfl))
  exact (((fin.subset inter_subset_right).union (fin.subset inter_subset_right)).union
    (fin.subset inter_subset_right)).union fin.sdiff

private theorem insufficient {r L g k u v w a b c d : ℕ}
    (gp : 0 < g) (gap : (r+1) * (2*(k+u+v+w)) < L)
    (total : L * g ≤ a + b + c + d)
    (prev : 2*a ≤ (2*k+L)*g) (hb : b ≤ u*g) (hc : c ≤ v*g)
    (rest : d ≤ (r+1)*(w*g)) : False := by
  have weak : 2 * (k+u+v+(r+1)*w) ≤ (r+1) * (2*(k+u+v+w)) := by
    rw [mul_left_comm (r+1) 2,mul_add (r+1)]
    exact Nat.mul_le_mul_left 2
      (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos r)) le_rfl)
  have lt := Nat.mul_lt_mul_of_pos_right (weak.trans_lt gap) gp
  rw [mul_assoc 2,add_mul,add_mul,add_mul,mul_assoc (r+1) w] at lt
  rw [add_mul,mul_assoc 2] at prev
  omega

theorem not_katetov_generated_of_infinite {s : Set ℕ} {A : Set (Set ℕ)}
    (ha : MaximalMod (ideal s) A) (many : s.Infinite) (t : Set ℕ) :
    ¬ Katetov (generatedMod (ideal s) A) (ideal t) := by
  rintro ⟨f,hf⟩
  have map : KatetovMap (generatedMod (weightedWidth rows (allowance s)) A)
      (weightedWidth rows (allowance t)) f := hf
  have base : KatetovMap (weightedWidth rows (allowance s))
      (weightedWidth rows (allowance t)) f :=
    fun a h => map a (le_generatedMod _ _ _ h)
  obtain ⟨w,_,test⟩ := uniform_pullback fin (locallyFinite_of_disjoint dis) (pos s) fin base
  obtain ⟨u,diag⟩ := diagonal_bound fin dis fin ha map
  obtain ⟨v,up⟩ := diagonal_bound fin dis (fun i => fin (i-1)) ha
    (reindex_target fin map (fun i => i-1))
  obtain ⟨k,down⟩ := matched_fibre_bound fin dis (fun i => fin (i+1)) (pos s)
    (fun i => pos t (i+1)) ha (reindex_target fin map (fun i => i+1)) 2
  obtain ⟨n,mark,late⟩ : ∃ n : ℕ, n+1 ∈ s ∧ 2 * (2*(k+u+v+w)) < n := by
    obtain ⟨j,hj,huge⟩ := many.exists_gt (2 * (2*(k+u+v+w))+1)
    cases j with
    | zero => omega
    | succ n => exact ⟨n,hj,by omega⟩
  have gap : (scale n+1) * (2*(k+u+v+w)) < scale (n+1) := by
    have small : scale n + 1 ≤ 2 * scale n := by have := scale_pos n; omega
    rw [scale]
    apply (Nat.mul_le_mul_right _ small).trans_lt
    rw [mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos n)
  have low : allowance t (n+1) ≤ scale (n+2) := upper t (n+1)
  have size : scale (n+1) * allowance t (n+1) ≤ (rows (n+1)).ncard := by
    rw [len]
    exact Nat.mul_le_mul_left _ low
  have prev : (rows n).ncard ≤ scale (n+1) * allowance s n := by
    rw [len,mul_comm (scale n)]
    exact Nat.mul_le_mul_left _ (lower s n)
  have mid : allowance t (n+1) ≤ allowance s (n+1) := by
    rw [show allowance s (n+1) = scale (n+2) by simp [allowance,mark]]
    exact low
  have upperRow : allowance t (n+1) ≤ allowance s (n+2) := low.trans (lower s _)
  refine insufficient (pos t (n+1)) gap
    (size.trans (four_parts (fin (n+1)) f (rows n) (rows (n+1)) (rows (n+2))))
    (down n _ prev) (diag (n+1) mid) (up (n+2) upperRow) ?_
  refine outside_rows (h := allowance s) (f := f) fin dis (fin (n+1))
    (fun a p => test a p (n+1)) fun i small => ?_
  by_cases early : i < n
  · right
    rw [len,mul_comm (scale i)]
    exact Nat.mul_le_mul (scale_mono.monotone (show i+1 ≤ n from early)) (lower s i)
  have below : i < n+3 := by
    by_contra! ge
    have gap' : w * scale (n+2) < scale (n+3) := by
      rw [show scale (n+3) = (n+4) * scale (n+2) from rfl]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (scale_pos (n+2))
    exact gap'.not_ge ((scale_mono.monotone ge).trans
      ((lower s i).trans (small.trans (Nat.mul_le_mul_left w low))))
  left
  rcases (show i = n ∨ i = n+1 ∨ i = n+2 by omega) with eq | eq | eq
  · rw [eq]
    exact subset_union_left.trans subset_union_left
  · rw [eq]
    exact subset_union_right.trans subset_union_left
  rw [eq]
  exact subset_union_right

/-- Only a finite source code and a cofinite target code can permit a
reduction from a maximal extension back to an unextended code. -/
theorem generated_extremes {s t : Set ℕ} {A : Set (Set ℕ)}
    (ha : MaximalMod (ideal s) A)
    (map : Katetov (generatedMod (ideal s) A) (ideal t)) :
    s.Finite ∧ (tᶜ).Finite := by
  exact ⟨by_contra fun many => not_katetov_generated_of_infinite ha many t map,
    by_contra fun many => not_katetov_generated_of_infinite_compl ha many map⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
