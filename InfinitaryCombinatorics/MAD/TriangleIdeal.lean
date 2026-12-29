import InfinitaryCombinatorics.MAD.TriangularMaximum
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# The ideal of eventual width loss on the triangle

Adjoin all pseudointersections of the column tails to the bounded-width
ideal. The resulting ideal is proper, but every tail is large in its
dual filter and all their pseudointersections are small. This rules out
Katětov reductions to ideals with positive pseudointersections.
-/

namespace InfinitaryCombinatorics.SetIdeal.Triangular
open Set MADTheory

/-- Bounded-width sets together with pseudointersections of the tails. -/
def W : SetIdeal ℕ :=
  generatedMod (blockWidth C) {s : Set ℕ | (chainPIdeal A).Small (· ∈ s)}

private theorem width_le_W : PcfProject.Ideal.Le (blockWidth C) W :=
  le_generatedMod _ _

theorem small_iff (s : Set ℕ) : W.Small (· ∈ s) ↔ WidthLoss A C s := by
  rw [W,generatedMod_small,widthLoss_iff antitone finite locallyFinite]
  constructor
  · rintro ⟨F,fin,inc,rest⟩
    refine ⟨s ∩ ⋃₀ F,inter_subset_left,?_,0,?_⟩
    · intro m
      have errors : (⋃ t ∈ F, t \ A m).Finite :=
        fin.biUnion fun t ht => (chainPIdeal_small A t).mp (inc ht) m
      apply errors.subset
      rintro i ⟨⟨_,t,ht,mem⟩,out⟩
      exact mem_iUnion₂.mpr ⟨t,ht,mem,out⟩
    exact (blockWidth C).subset_small rest fun _ h =>
      ⟨h.1.1,fun mem => h.2 ⟨h.1.1,mem⟩⟩
  rintro ⟨D,_,almost,n,rest⟩
  refine ⟨{D},finite_singleton _,singleton_subset_iff.mpr ((chainPIdeal_small A D).mpr almost),?_⟩
  rw [sUnion_singleton]
  apply (blockWidth C).subset_small ((blockWidth C).union_small rest (compl_small n))
  intro i hi
  by_cases h : i ∈ A n
  · exact Or.inl ⟨⟨hi.1,h⟩,hi.2⟩
  exact Or.inr h

theorem admissible_W : Admissible W := by
  refine ⟨fun h => not_widthLoss ((small_iff univ).mp h),fun i => ?_⟩
  exact width_le_W _ ((blockWidth_admissible proper).2 i)

/-- A positive pseudointersection of the pulled-back tails would have
positive image, yet that image is one of the generators of W. -/
theorem not_katetovMap_W {J : SetIdeal ℕ} (hj : Admissible J)
    (pp : PositivePseudointersections J) (f : ℕ → ℕ) : ¬ KatetovMap W J f := by
  intro h
  let B (n : ℕ) := f ⁻¹' A n
  have dec : Antitone B := fun _ _ le => preimage_mono (antitone le)
  have pos (n) : Positive J (B n) := by
    intro small
    have other := h (A n)ᶜ (width_le_W _ (compl_small n))
    exact hj.1 (J.subset_small (J.union_small small other) fun i _ => Classical.em (f i ∈ A n))
  obtain ⟨Z,large,almost⟩ := pp B dec pos
  apply katetovMap_iff_image.mp h Z large
  unfold W
  apply generatedMod_mem
  change (chainPIdeal A).Small (· ∈ f '' Z)
  refine (chainPIdeal_small A _).mpr fun n => ?_
  unfold AlmostSubset
  rw [← image_sdiff_preimage]
  exact (almost n).image f

end InfinitaryCombinatorics.SetIdeal.Triangular
