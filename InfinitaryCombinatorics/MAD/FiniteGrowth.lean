import InfinitaryCombinatorics.MAD.PositiveCoverRows

/-!
# A positive remainder after deleting the growing generators

If only finitely many generators have growing width, delete all of
them. Each other generator has bounded width on the retained rows.
The remaining domain therefore sees every set in the generated ideal
as a set of bounded width.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem finite_growth_remainder {C : ℕ → Set ℕ} {A : Set (Set ℕ)} {Y E : Set ℕ}
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : Positive (generatedMod (blockWidth C) A) (domain C Y E))
    (stable : ∀ a ∈ A, grows C (Y ∩ a) E ∨ ∃ r : ℕ, ∀ n ∈ E, (Y ∩ a ∩ C n).ncard ≤ r)
    (fin : {a ∈ A | grows C (Y ∩ a) E}.Finite) :
    ∃ W ⊆ Y, Positive (blockWidth C) W ∧ ∀ s : Set ℕ,
      (generatedMod (blockWidth C) A).Small (· ∈ s) →
        (blockWidth C).Small (· ∈ (s ∩ W : Set ℕ)) := by
  let F := {a ∈ A | grows C (Y ∩ a) E}
  let W := domain C (Y \ ⋃₀ F) E
  have pw : Positive (generatedMod (blockWidth C) A) W :=
    positive_rows_delete pos fin (fun _ m => m.1)
  have sub : W ⊆ Y := fun _ m => m.1.1
  have bound : PcfProject.Ideal.Le (generatedMod (blockWidth C) A)
      ((blockWidth C).localize (· ∈ W)) := by
    refine generatedMod_le_iff.mpr ⟨fun _ h => (blockWidth C).subset_small h (fun _ m => m.1),?_⟩
    intro a ha
    change (blockWidth C).Small (· ∈ (a ∩ W : Set ℕ))
    rcases stable a ha with growth | ⟨r,limit⟩
    · exact (blockWidth C).subset_small (blockWidth C).empty_small fun _ m =>
        m.2.1.2 ⟨a,⟨ha,growth⟩,m.1⟩
    refine ⟨r,fun n => ?_⟩
    change ((a ∩ W) ∩ C n).encard ≤ (r : ENat)
    by_cases hn : n ∈ E
    · have incl : (a ∩ W) ∩ C n ⊆ Y ∩ a ∩ C n := fun _ m => ⟨⟨sub m.1.2,m.1.1⟩,m.2⟩
      have finite : (Y ∩ a ∩ C n).Finite := (hc n).subset inter_subset_right
      apply (encard_le_encard incl).trans
      rw [← finite.cast_ncard_eq]
      exact Nat.cast_le.mpr (limit n hn)
    have empty : (a ∩ W) ∩ C n = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨⟨_,hx⟩,xn⟩
      obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp hx.2
      exact disjoint_left.mp (dis (show j ≠ n from fun eq => hn (eq ▸ hj))) xj xn
    simp [empty]
  exact ⟨W,sub,fun h => pw (le_generatedMod _ A _ h),fun _ hs => bound _ hs⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
