import InfinitaryCombinatorics.MAD.TriangleReduction
import InfinitaryCombinatorics.MAD.UniversalSelection
import InfinitaryCombinatorics.MAD.TriangleProduct

/-!
# Testing descending chains on one triangular ideal

A triangle placed in a positive domain tests all levels of a single
chain. Positivity at every level yields a positive pseudointersection
after adjoining the old almost disjoint family.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

variable {ι : Type} {A : ι → ℕ → Set ℕ} {θ : Cardinal.{0}}

/-- A single test on the triangular support rules out all disjoint
finite block obstructions below both cardinal bounds. -/
theorem noWidthObstruction_of_triangle (dec : ∀ i, Antitone (A i))
    (orth : OrthogonalIdeals (fun i => chainPIdeal (A i)))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (test : ∀ u : ℕ → ℕ, Triangular.support.InjOn u →
      ∃ i, ∀ n, Positive Triangular.W (u ⁻¹' A i n)) :
    NoWidthObstruction (fun i => chainPIdeal (A i)) θ := by
  intro C hc dis T obs
  have proper : (blockWidth C).IsProper := fun all =>
    obs.1 (le_generatedMod _ _ _ ((blockWidth C).subset_small all fun _ _ => trivial))
  have hj := blockWidth_admissible proper
  -- In particular this selects against the family of maximum traces.
  apply obs.not_selection hj orth
  intro B ha le _ _ pos
  let J := generatedMod (blockWidth C) B
  obtain ⟨r,u,_,lands,inj,reduce⟩ := BlockRows.triangle_reduction ha
    (le.trans_lt size) (le.trans_lt split) hc dis pos
  obtain ⟨i,wide⟩ := test u inj
  have good (n : ℕ) : Positive J (T ∩ A i n) := by
    intro small
    apply wide n
    apply Triangular.small_of_on (reduce (T ∩ A i n) small)
    rintro x ⟨hx,supp⟩
    obtain ⟨k,j,hkj,rfl⟩ := mem_iUnion.mp supp
    exact ⟨(lands k j hkj).1,hx⟩
  have adm : Admissible J := generatedMod_admissible (A := B) hj
    (fun all => pos (J.subset_small all fun _ _ => trivial))
  have plus := (adMod_active hj ha).generatedMod_pPlus hj
    (blockWidth_fsigma hc).positivePseudointersections
  rw [generatedMod_active] at plus
  obtain ⟨E,small,large⟩ := (traceActive_chainPIdeal_iff (T := T) (dec i) adm plus).mpr good
  exact ⟨E ∩ T,inter_subset_right,large,i,
    (chainPIdeal (A i)).subset_small small fun _ h => h.1⟩

/-- The pair of free ultrafilters can depend on the placement. For
that placement the same product reads all levels of the chosen chain. -/
theorem noWidthObstruction_of_triangle_product (dec : ∀ i, Antitone (A i))
    (orth : OrthogonalIdeals (fun i => chainPIdeal (A i)))
    (size : θ < almostDisjointnessNumber) (split : θ < R0.splittingNumber)
    (test : ∀ u : ℕ → ℕ, Triangular.support.InjOn u →
      ∃ (i : ι) (U V : SetIdeal ℕ), Admissible U ∧ Admissible V ∧
        U.IsUltrafilterDual ∧ V.IsUltrafilterDual ∧
        ∀ n, u ⁻¹' A i n ∈ dual ((U.product V).pushforward Triangular.code)) :
    NoWidthObstruction (fun i => chainPIdeal (A i)) θ := by
  apply noWidthObstruction_of_triangle dec orth size split
  intro u inj
  obtain ⟨i,U,V,hu,hv,uu,uv,levels⟩ := test u inj
  obtain ⟨_,ul,le⟩ := Triangular.product_extension hu hv uu uv
  refine ⟨i,fun n small => ?_⟩
  exact ul.not_small_and_compl_small (· ∈ (u ⁻¹' A i n : Set ℕ)) ⟨le _ small,levels n⟩

end InfinitaryCombinatorics.MADTheory
