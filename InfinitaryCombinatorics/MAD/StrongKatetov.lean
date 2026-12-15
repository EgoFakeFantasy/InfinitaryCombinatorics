import InfinitaryCombinatorics.MAD.Katetov
import InfinitaryCombinatorics.MAD.Completion

/-!
# Strong Katětov maps and MAD ideals

O. Guzmán, *Katětov order on MAD families*, Definitions 6 and 20,
Lemmas 15, 21(2,4,5), 22(1–3). A strong map must also send small sets to small
sets. This extra condition is not the finite-to-one condition of ≤KB.

An ordinary reduction between MAD ideals has finite fibers on each
member except for finitely many members. When the family on the left
is weakly tight we also control the images. Repairing on a single
small set then gives a strong map without changing either family.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal PcfProject.Ideal

namespace SetIdeal
variable {X Y Z : Type} {I : SetIdeal X} {J : SetIdeal Y} {K : SetIdeal Z}

def StrongKatetovMap (I : SetIdeal X) (J : SetIdeal Y) (f : Y → X) : Prop :=
  KatetovMap I J f ∧ ∀ s : Set Y, J.Small (· ∈ s) → I.Small (· ∈ (f '' s : Set X))

def StrongKatetov (I : SetIdeal X) (J : SetIdeal Y) : Prop :=
  ∃ f : Y → X, StrongKatetovMap I J f

theorem StrongKatetovMap.comp {f : Y → X} {g : Z → Y}
    (hf : StrongKatetovMap I J f) (hg : StrongKatetovMap J K g) :
    StrongKatetovMap I K (f ∘ g) := by
  refine ⟨fun _ hs => hg.1 _ (hf.1 _ hs),fun s hs => ?_⟩
  have h := hf.2 _ (hg.2 _ hs)
  rwa [image_image] at h

theorem StrongKatetov.katetov (h : StrongKatetov I J) : Katetov I J :=
  h.imp fun _ hf => hf.1

theorem StrongKatetov.refl (I : SetIdeal X) : StrongKatetov I I :=
  ⟨id,fun _ h => h,fun s h => by rwa [image_id]⟩

theorem StrongKatetov.trans (h : StrongKatetov I J) (k : StrongKatetov J K) :
    StrongKatetov I K := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨_,hf.comp hg⟩

end SetIdeal

/-- Image test for the whole generated ideal, including the finite error. -/
theorem InIdeal.image {X Y : Type} {A : Set (Set X)} {B : Set (Set Y)}
    {f : X → Y} {s : Set X} (hs : InIdeal A s)
    (h : ∀ a ∈ A, InIdeal B (f '' a)) : InIdeal B (f '' s) := by
  obtain ⟨F,hF,hsub,hcov⟩ := hs
  let U := ⋃ a ∈ F, a
  have hu : InIdeal B (f '' U) := by
    unfold U
    clear hcov
    induction F, hF using Set.Finite.induction_on with
    | empty => simpa using inIdeal_of_finite B (finite_empty (α := Y))
    | @insert a F _ _ ih =>
      rw [biUnion_insert,image_union]
      exact (h a (hsub (mem_insert _ _))).union (ih ((subset_insert _ _).trans hsub))
  have he : InIdeal B (f '' (s \ U)) := inIdeal_of_finite _ (hcov.image f)
  apply (hu.union he).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases hm : x ∈ U
  · exact Or.inl (mem_image_of_mem _ hm)
  · exact Or.inr (mem_image_of_mem _ ⟨hx,hm⟩)

namespace MADTheory
open Cardinal

variable {X Y : Type} {A : Set (Set X)} {B : Set (Set Y)}

private theorem pull_hit {f : Y → X} {b : Set Y} {a : Set X}
    (h : (f '' b ∩ a).Infinite) : (b ∩ f ⁻¹' a).Infinite :=
  Infinite.of_image f (by rwa [image_inter_preimage])

theorem Tight.of_katetov (ha : Tight A) (hb : R0.AlmostDisjoint B)
    (hk : Katetov (generatedIdeal A) (generatedIdeal B)) : Tight B := by
  obtain ⟨f,hf⟩ := hk
  refine ⟨hb,fun s hs => ?_⟩
  obtain ⟨a,hm,hi⟩ := ha.2 (fun i => f '' s i)
    (fun i => katetovMap_iff_image.mp hf _ (hs i))
  exact ⟨f ⁻¹' a,hf _ hm,fun i => pull_hit (hi i)⟩

theorem WeaklyTight.of_katetov (ha : WeaklyTight A) (hb : R0.AlmostDisjoint B)
    (hk : Katetov (generatedIdeal A) (generatedIdeal B)) : WeaklyTight B := by
  obtain ⟨f,hf⟩ := hk
  refine ⟨hb,fun s hs => ?_⟩
  obtain ⟨a,hm,hi⟩ := ha.2 (fun i => f '' s i)
    (fun i => katetovMap_iff_image.mp hf _ (hs i))
  exact ⟨f ⁻¹' a,hf _ hm,hi.mono fun _ h => pull_hit h⟩

section Nat
variable {A B : Set (Set ℕ)} {f : ℕ → ℕ}

/-- If a proposed witness has an infinite fiber on each of infinitely
many distinct members, the corresponding values define a reduction to Fin. -/
theorem finite_bad_fibers (ha : MAD A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    {b ∈ B | ∃ n, (b ∩ f ⁻¹' {n}).Infinite}.Finite := by
  apply not_infinite.mp
  intro hi
  let e := hi.natEmbedding _
  let b := fun k => (e k).val
  have inj : Function.Injective b := Subtype.val_injective.comp e.injective
  choose g hg using fun k => (e k).property.2
  refine (mad_iff_not_katetov_fin ha.1).mp ha ⟨g,fun s hs => ?_⟩
  apply ((ideal_traces_finite hb (hf s hs)).preimage inj.injOn).subset
  intro k hk
  have htk : (b k ∩ f ⁻¹' {g k}).Infinite := hg k
  refine ⟨(e k).property.1,htk.mono ?_⟩
  intro x hx
  refine ⟨?_,hx.1⟩
  change f x ∈ s
  rw [show f x = g k from hx.2]
  exact hk

private theorem image_infinite_of_fibers {b : Set ℕ} (hb : b.Infinite)
    (hf : ∀ n, (b ∩ f ⁻¹' {n}).Finite) : (f '' b).Infinite := by
  intro he
  exact hb ((he.biUnion (fun n _ => hf n)).subset fun x hx =>
    mem_iUnion₂.mpr ⟨f x,mem_image_of_mem _ hx,hx,rfl⟩)

theorem finite_bad_images (ha : MAD A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    {b ∈ B | (f '' b).Finite}.Finite := by
  apply (finite_bad_fibers ha hb hf).subset
  rintro b ⟨h,he⟩
  refine ⟨h,?_⟩
  by_contra! hn
  exact image_infinite_of_fibers (hb.1 _ h) hn he

theorem WeaklyTight.finite_positive_images (ha : WeaklyTight A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    {b ∈ B | ¬ InIdeal A (f '' b)}.Finite := by
  apply not_infinite.mp
  intro hi
  let e := hi.natEmbedding _
  let b := fun k => (e k).val
  have inj : Function.Injective b := Subtype.val_injective.comp e.injective
  obtain ⟨a,hm,hh⟩ := ha.2 (fun k => f '' b k) (fun k => (e k).property.2)
  apply hh (((ideal_traces_finite hb (hf a hm)).preimage inj.injOn).subset ?_)
  intro k hk
  exact ⟨(e k).property.1,by rw [inter_comm]; exact pull_hit (f := f) (a := a) (b := b k) hk⟩

/-- Repair a witness on the union of a finite exceptional subfamily.
The modified function agrees with the old one off that union. -/
theorem WeaklyTight.strong_repair (ha : WeaklyTight A) (hb : ADFamily B)
    (hf : KatetovMap (generatedIdeal A) (generatedIdeal B) f) :
    ∃ S, InIdeal B S ∧ ∃ g : ℕ → ℕ, EqOn g f Sᶜ ∧
      StrongKatetovMap (generatedIdeal A) (generatedIdeal B) g := by
  classical
  let D := {b ∈ B | ¬ InIdeal A (f '' b)}
  let S := ⋃₀ D
  have hs : InIdeal B S :=
    ⟨D,ha.finite_positive_images hb hf,fun _ h => h.1,
      by rw [← sUnion_eq_biUnion]; exact .refl _⟩
  obtain ⟨a,hm⟩ := ha.1.1.nonempty
  obtain ⟨z,hz⟩ := (ha.1.2.1 _ hm).nonempty
  let g (y : ℕ) := if y ∈ S then z else f y
  refine ⟨S,hs,g,fun y h => if_neg h,?_,?_⟩
  · intro u hu
    have hv : InIdeal B (f ⁻¹' u) := hf _ hu
    apply (hs.union hv).mono
    intro y hy
    by_cases h : y ∈ S
    · exact Or.inl h
    · right
      change g y ∈ u at hy
      rwa [show g y = f y from if_neg h] at hy
  intro u hu
  refine InIdeal.image hu ?_
  intro b h
  by_cases he : b ∈ D
  · apply (inIdeal_of_mem hm).mono
    rintro _ ⟨x,hx,rfl⟩
    rwa [show g x = z from if_pos (show x ∈ S from ⟨b,he,hx⟩)]
  have hi : InIdeal A (f '' b) := Classical.byContradiction fun hn => he ⟨h,hn⟩
  apply ((inIdeal_of_mem hm).union hi).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases hxs : x ∈ S
  · exact Or.inl (by rwa [show g x = z from if_pos hxs])
  · exact Or.inr (by rw [show g x = f x from if_neg hxs]; exact mem_image_of_mem _ hx)

theorem WeaklyTight.strong_iff_katetov (ha : WeaklyTight A) (hb : ADFamily B) :
    StrongKatetov (generatedIdeal A) (generatedIdeal B) ↔
      Katetov (generatedIdeal A) (generatedIdeal B) := by
  refine ⟨StrongKatetov.katetov,?_⟩
  rintro ⟨f,hf⟩
  obtain ⟨_,_,g,_,hg⟩ := ha.strong_repair hb hf
  exact ⟨g,hg⟩

/-- Cardinality is antitone on MAD ideals. A finite exceptional set
plus finitely many infinite traces for each generator suffice. -/
theorem mad_card_of_katetov (ha : MAD A) (hb : ADFamily B)
    (hk : Katetov (generatedIdeal A) (generatedIdeal B)) : #B ≤ #A := by
  obtain ⟨f,hf⟩ := hk
  let D := {b ∈ B | (f '' b).Finite}
  let T (a : Set ℕ) := D ∪ traces B (f ⁻¹' a)
  have ht (a) (h : a ∈ A) : (T a).Finite :=
    (finite_bad_images ha hb hf).union (ideal_traces_finite hb (hf a (inIdeal_of_mem h)))
  have hc : B ⊆ ⋃ a ∈ A, T a := by
    intro b h
    by_cases hi : (f '' b).Finite
    · obtain ⟨a,hm⟩ := ha.1.1.nonempty
      exact mem_iUnion₂.mpr ⟨a,hm,Or.inl ⟨h,hi⟩⟩
    obtain ⟨a,hm,he⟩ := ha.2 _ hi
    exact mem_iUnion₂.mpr ⟨a,hm,Or.inr ⟨h,by rw [inter_comm]; exact pull_hit he⟩⟩
  calc
    #B ≤ #(⋃ a ∈ A, T a) := mk_le_mk_of_subset hc
    _ ≤ #A * ⨆ a : A, #(T a.val) := mk_biUnion_le T A
    _ ≤ #A * ℵ₀ := mul_le_mul_right
      (ciSup_le' fun a : A => le_aleph0_iff_set_countable.mpr (ht _ a.property).countable) _
    _ = #A := mul_aleph0_eq (aleph0_le_mk_iff.mpr ha.1.1.to_subtype)

/-- This is a greatest class, not merely a maximal one. -/
def KatetovTop (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ B : Set (Set ℕ), MAD B → Katetov (generatedIdeal B) (generatedIdeal A)

theorem KatetovTop.card_eq (ha : KatetovTop A) : #A = almostDisjointnessNumber := by
  obtain ⟨B,hb,hc⟩ := exists_minimum_mad_nat
  exact le_antisymm ((mad_card_of_katetov hb ha.1.1.2 (ha.2 B hb)).trans_eq hc)
    (almostDisjointnessNumber_le ha.1)

theorem KatetovTop.weaklyTight (ha : KatetovTop A) (h : ∃ B : Set (Set ℕ), WeaklyTight B) :
    WeaklyTight A := by
  obtain ⟨B,hb⟩ := h
  exact hb.of_katetov ha.1.1 (ha.2 _ hb.mad)

theorem KatetovTop.tight (ha : KatetovTop A) (h : ∃ B : Set (Set ℕ), Tight B) :
    Tight A := by
  obtain ⟨B,hb⟩ := h
  exact hb.of_katetov ha.1.1 (ha.2 _ hb.weaklyTight.mad)

end Nat
end MADTheory
end InfinitaryCombinatorics
