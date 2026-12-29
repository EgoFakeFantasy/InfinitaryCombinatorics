import InfinitaryCombinatorics.MAD.WeightedWidth
import InfinitaryCombinatorics.MAD.BlockAssembly

/-!
# Testing a Katětov reduction on sets of unit width

There is a uniform constant for all unit tests. Otherwise we can
make finite witnesses with arbitrarily large inverse images, away
from each previously used finite set of values. Glue these witnesses
on disjoint bands of block indices.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set

variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ} {f : ℕ → ℕ}

/-- One multiplier works uniformly on the entire first level of the
source ideal. Neither family of blocks has to be disjoint. -/
theorem uniform_pullback (hc : ∀ n, (C n).Finite)
    (loc : ∀ i, {n | i ∈ C n}.Finite) (pos : ∀ n, 0 < h n)
    (hd : ∀ j, (D j).Finite) (map : KatetovMap (weightedWidth C h) (weightedWidth D g) f) :
    ∃ k : ℕ, 0 < k ∧ ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) →
      ∀ j, (f ⁻¹' s ∩ D j).ncard ≤ k * g j := by
  classical
  let P (k : ℕ) (s : Set ℕ) := (∀ n, (s ∩ C n).ncard ≤ h n) ∧
    ∃ j, k * g j < (f ⁻¹' s ∩ D j).ncard
  by_contra! bad
  have step (k : ℕ) (F : Set ℕ) (fin : F.Finite) :
      ∃ W : Set ℕ, W.Finite ∧ Disjoint W F ∧ P k W := by
    have sm : (weightedWidth C h).Small (· ∈ F) :=
      (small_iff hc _).mpr ⟨F.ncard,fun n =>
        (ncard_le_ncard inter_subset_left fin).trans (Nat.le_mul_of_pos_right _ (pos n))⟩
    obtain ⟨l,hl⟩ := (small_iff hd _).mp (map F sm)
    obtain ⟨s,cap,j,large⟩ := bad (k + l + 1) (Nat.succ_pos _)
    let W := (s \ F) ∩ (f '' D j)
    have into : W ⊆ s := inter_subset_left.trans sdiff_subset
    refine ⟨W,((hd j).image f).subset inter_subset_right,
      disjoint_left.mpr (fun _ m => m.1.2),fun n =>
        (ncard_le_ncard (inter_subset_inter into (Subset.rfl : C n ⊆ C n))
          ((hc n).subset inter_subset_right)).trans (cap n),j,?_⟩
    by_contra! le
    have sub : f ⁻¹' s ∩ D j ⊆ (f ⁻¹' W ∩ D j) ∪ (f ⁻¹' F ∩ D j) := by
      rintro x ⟨hx,mem⟩
      by_cases e : f x ∈ F
      · exact Or.inr ⟨e,mem⟩
      exact Or.inl ⟨⟨⟨hx,e⟩,mem_image_of_mem f mem⟩,mem⟩
    have finite : ((f ⁻¹' W ∩ D j) ∪ (f ⁻¹' F ∩ D j)).Finite :=
      (hd j).subset (union_subset inter_subset_right inter_subset_right)
    apply large.not_ge
    calc
      _ ≤ _ := ncard_le_ncard sub finite
      _ ≤ _ := ncard_union_le _ _
      _ ≤ k * g j + l * g j := Nat.add_le_add le (hl j)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨S,good,sep⟩ := MADTheory.assemble_blocks hc loc P step
  have sm : (weightedWidth C h).Small (· ∈ ⋃ k, S k) := by
    apply (small_iff hc _).mpr
    refine ⟨1,fun n => ?_⟩
    obtain ⟨i,sub⟩ := sep n
    have inc : (⋃ k, S k) ∩ C n ⊆ S i ∩ C n := subset_inter sub inter_subset_right
    rw [one_mul]
    exact (ncard_le_ncard inc ((hc n).subset inter_subset_right)).trans ((good i).1 n)
  obtain ⟨k,bound⟩ := (small_iff hd _).mp (map _ sm)
  obtain ⟨j,large⟩ := (good k).2
  have sub : f ⁻¹' S k ∩ D j ⊆ f ⁻¹' (⋃ k, S k) ∩ D j :=
    fun _ m => ⟨mem_iUnion.mpr ⟨k,m.1⟩,m.2⟩
  exact large.not_ge ((ncard_le_ncard sub ((hd j).subset inter_subset_right)).trans (bound j))

end InfinitaryCombinatorics.SetIdeal.weightedWidth
