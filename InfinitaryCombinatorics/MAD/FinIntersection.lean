import InfinitaryCombinatorics.MAD.FamilyIdeal
import InfinitaryCombinatorics.MAD.FinIntersectionLower

/-! Finitely intersecting (FI) families: closure under subfamilies, upward preservation of non-FI,
and the two-trace obstruction to FI. -/

namespace InfinitaryCombinatorics
open Set
universe u
variable {X : Type u}

abbrev FinSequence := R0.FinSequence
abbrev FinIntersecting := @R0.FinIntersecting
abbrev Splits := R0.Splits
abbrev Splitting := R0.Splitting
noncomputable abbrev splittingNumber := R0.splittingNumber

theorem centered_mono {S T : Set (Set ℕ)} (hT : R0.Centered T) (hST : S ⊆ T) :
    R0.Centered S := fun F hF => hT F (hF.trans hST)

theorem finIntersecting_mono {A B : Set (Set X)} (hB : R0.FinIntersecting B)
    (hAB : A ⊆ B) : R0.FinIntersecting A := by
  intro C
  obtain ⟨i, hi, hBi⟩ := hB C
  refine ⟨i, hi, centered_mono hBi ?_⟩
  rintro t ⟨ht, a, ha, rfl⟩
  exact ⟨ht, a, hAB ha, rfl⟩

theorem not_finIntersecting_of_subset {A B : Set (Set X)}
    (hA : ¬ R0.FinIntersecting A) (hAB : A ⊆ B) : ¬ R0.FinIntersecting B :=
  fun hB => hA (finIntersecting_mono hB hAB)

/-- A two-trace obstruction suffices; no AD assumption is needed. -/
theorem not_finIntersecting_of_split_traces (A : Set (Set X)) (C : FinSequence X)
    (h : ∀ i : Set ℕ, i.Infinite → ∃ a ∈ A, ∃ b ∈ A,
      (i ∩ R0.trace C a).Infinite ∧ (i ∩ R0.trace C b).Infinite ∧
      Disjoint (i ∩ R0.trace C a) (i ∩ R0.trace C b)) : ¬ R0.FinIntersecting A := by
  intro hA
  obtain ⟨i, hi, hcenter⟩ := hA C
  obtain ⟨a, ha, b, hb, hia, hib, hd⟩ := h i hi
  have ht : i ∩ R0.trace C a ∈ R0.retainedTraces C A i := ⟨hia, a, ha, rfl⟩
  have hu : i ∩ R0.trace C b ∈ R0.retainedTraces C A i := ⟨hib, b, hb, rfl⟩
  have hsub := insert_subset ht (singleton_subset_iff.mpr hu)
  have hInf := hcenter _ hsub (by simp) (by simp)
  simp only [biInter_insert, biInter_singleton] at hInf
  exact hInf (finite_empty.subset (fun _ hx => (Set.disjoint_left.mp hd hx.1 hx.2).elim))

end InfinitaryCombinatorics
