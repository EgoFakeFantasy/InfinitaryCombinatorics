import InfinitaryCombinatorics.MAD.WeakTight
import InfinitaryCombinatorics.Filters.Reductions

/-! A direct diagonal step for the no-top theorem of Guzmán,
*Katětov order on MAD families*, Corollary 28. In the intermediate
almost disjoint family every positive set has an infinite orthogonal
subset. This suffices to diagonalize against ordinary Katětov maps,
without first changing them to strong maps on a restriction. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants

variable {A B : Set (Set ℕ)} {f : ℕ → ℕ}

/-- If old small sets still have small preimages, infinitely many
source generators have positive image. Use a section on an orthogonal
set, not an arbitrary infinite preimage (it might have finite image). -/
theorem positive_generator_images
    (escape : ∀ u, ¬ InIdeal A u → ∃ y ⊆ u, y.Infinite ∧ y ∈ Orthogonal A)
    (hb : MAD B) (hf : ∀ s, InIdeal A s → InIdeal B (f ⁻¹' s)) :
    {b ∈ B | ¬ InIdeal A (f '' b)}.Infinite := by
  classical
  let D := {b ∈ B | ¬ InIdeal A (f '' b)}
  let U := ⋃ b ∈ D, b
  intro hd
  have hu : InIdeal B U := ⟨D,hd,fun _ h => h.1,almostSubset_of_subset Subset.rfl⟩
  have hp : ¬ InIdeal A (f '' Uᶜ) := by
    intro h
    apply ideal_proper_of_infinite_ad hb.1
    refine (hu.union (hf _ h)).mono ?_
    exact fun x _ => or_iff_not_imp_left.mpr fun hx => mem_image_of_mem f hx
  obtain ⟨y,hy,hi,ho⟩ := escape _ hp
  choose g hg he using fun i : y => hy i.property
  have inj : Function.Injective g := by
    intro i j eq
    exact Subtype.ext ((he i).symm.trans ((congrArg f eq).trans (he j)))
  haveI : Infinite y := hi.to_subtype
  obtain ⟨b,hm,hit⟩ := hb.2 _ (infinite_range_of_injective inj)
  have inj' : InjOn f (range g ∩ b) := by
    rintro _ ⟨⟨i,rfl⟩,_⟩ _ ⟨⟨j,rfl⟩,_⟩ eq
    exact congrArg g (Subtype.ext ((he i).symm.trans (eq.trans (he j))))
  have nd : b ∉ D := by
    intro hn
    obtain ⟨x,⟨i,rfl⟩,hx⟩ := hit.nonempty
    exact hg i (mem_iUnion₂.mpr ⟨b,hn,hx⟩)
  have small : InIdeal A (f '' b) := Classical.byContradiction fun hn => nd ⟨hm,hn⟩
  apply hit.image inj'
  apply (orthogonal_generated_iff.mpr ho (f '' b) small).subset
  rintro _ ⟨_,⟨⟨i,rfl⟩,hi⟩,rfl⟩
  exact ⟨(he i).symm ▸ i.property,mem_image_of_mem _ hi⟩

/-- A single new generator meeting infinitely many distinct image rows
infinitely often forces a positive preimage in the old MAD ideal. -/
theorem positive_pullback {u : Set ℕ} {b : ℕ → Set ℕ}
    (hb : ADFamily B) (hm : ∀ i, b i ∈ B) (inj : Function.Injective b)
    (hit : {i | (f '' b i ∩ u).Infinite}.Infinite) : ¬ InIdeal B (f ⁻¹' u) := by
  intro hs
  apply hit.image inj.injOn
  apply (ideal_traces_finite hb hs).subset
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨hm i, Infinite.of_image f (Infinite.mono ?_ hi)⟩
  rintro _ ⟨⟨x,hx,rfl⟩,hu⟩
  exact ⟨x,⟨hu,hx⟩,rfl⟩

namespace WeakTower
variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}

def Blocked (B : Set (Set ℕ)) (f : ℕ → ℕ) (A : Set (Set ℕ)) :=
  ∃ s, InIdeal A s ∧ ¬ InIdeal B (f ⁻¹' s)

theorem block (st : Stage D M) (hx : PositiveSplitters (range X))
    (hc : ColumnSplitting (range X)) (hsb : R0.splittingNumber ≤ boundingNumber)
    (hb : MAD B) (f : ℕ → ℕ) :
    ∃ p, Extends D M p ∧ ∀ A, family D (insert p M) ⊆ A → Blocked B f A := by
  classical
  by_cases hf : ∀ s, InIdeal (family D M) s → InIdeal B (f ⁻¹' s)
  · have escape (s) (hp : ¬ InIdeal (family D M) s) :
        ∃ y ⊆ s, y.Infinite ∧ y ∈ Orthogonal (family D M) := by
      obtain ⟨y,sub,hi,ho,_⟩ := tagged_escape st hx
        (hsb.trans boundingNumber_le_almostDisjointnessNumber) hp
      exact ⟨y,sub,hi,ho⟩
    let e := (positive_generator_images escape hb hf).natEmbedding _
    let b (i) := (e i).val
    have inj : Function.Injective b := Subtype.val_injective.comp e.injective
    obtain ⟨p,a,eq,dis,hi,ho,_,hit⟩ := column_escape st hx hc hsb
      (fun i => f '' b i) (fun i => (e i).property.2)
    have he : family D (insert p M) = insert a (family D M) := by
      rw [family_insert,eq,singleton_union]
    exact ⟨p,⟨he.symm ▸ ad_insert_orthogonal st.ad hi ho,separate_insert st.sep dis⟩,
      fun _ sub => ⟨a,inIdeal_of_mem (sub (he.symm ▸ mem_insert _ _)),
        positive_pullback hb.1.2 (fun i => (e i).property.1) inj hit⟩⟩
  push Not at hf
  obtain ⟨s,hs,hn⟩ := hf
  exact ⟨skip X,st.skip,fun _ h => ⟨s,ideal_grow ((family_mono (subset_insert _ _)).trans h) hs,hn⟩⟩

end WeakTower
end InfinitaryCombinatorics.MADTheory
