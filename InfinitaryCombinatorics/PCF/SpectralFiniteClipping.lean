import InfinitaryCombinatorics.PCF.SpectralCondensation

/-!
# Restricting a generator to finitely many specified tests

A test that contains the label in its spectrum can absorb an entire row
after a finite refinement. The tests themselves need not form a
nested family and their labels can be arbitrarily far above this row.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- Restrict a generator to any finite list of unsplit supporting tests. -/
theorem Generates.finite_clip {Y : Type*} {A : Set I} (ha : Generates a ν A)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (T : Y → Set I) {J : Set Y} (fin : J.Finite)
    (whole : ∀ y ∈ J, UnsplitSpectrum a (T y)) (test : ∀ y ∈ J, OnSupport a (T y) ν) :
    ∃ B ⊆ A, Generates a ν B ∧ ∀ y ∈ J, B ⊆ T y := by
  classical
  induction J,fin using Set.Finite.induction_on with
  | empty => exact ⟨A,Subset.rfl,ha,by simp⟩
  | @insert y J _ _ ih =>
    obtain ⟨B,sub,hB,part⟩ := ih (fun z hz => whole z (mem_insert_of_mem _ hz))
      (fun z hz => test z (mem_insert_of_mem _ hz))
    refine ⟨B ∩ T y,inter_subset_left.trans sub,?_,?_⟩
    · refine generator_of_ultra (S := B ∩ T y) hr hp ?_ ?_
      · exact (belowIdeal a _).subset_small hB.small (fun i (h : i ∈ B ∩ T y) => h.1)
      intro U hu hν hs
      have drop : U.Small (· ∈ (T y))ᶜ := by
        by_contra hn
        exact whole y (mem_insert _ _) ν (test y (mem_insert _ _)) ⟨U,hu,hn,hν⟩
      apply ultra_generator hr hp hB hu hν
      exact U.subset_small (U.union_small hs drop) fun i hi =>
        or_iff_not_imp_right.mpr fun h => ⟨hi,not_not.mp h⟩
    intro z hz
    rcases mem_insert_iff.mp hz with rfl|h
    · exact inter_subset_right
    exact inter_subset_left.trans (part z h)

end InfinitaryCombinatorics.PCF
