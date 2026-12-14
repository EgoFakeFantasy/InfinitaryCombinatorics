import InfinitaryCombinatorics.Forcing.MadMathiasImage
import InfinitaryCombinatorics.Filters.Blass

/-! Katětov and finite-to-one tests using ground direct images of
the Mathias name. These tests are about these particular images, not
arbitrary names in the completion. -/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal

variable {A B : Set (Set ℕ)} {u s : Set ℕ} {f : ℕ → ℕ}

/-- The image of the generic for B is infinite and orthogonal to A. -/
def DiagonalImage (A B : Set (Set ℕ)) (u : Set ℕ) (f : ℕ → ℕ) : Prop :=
  InfiniteName (imageValue B u f) ∧ ∀ a ∈ A, finiteOn (imageValue B u f) a = ⊤

theorem DiagonalImage.small (h : DiagonalImage A B u f) (hs : InIdeal A s) :
    SmallTail B u f s :=
  image_finite_iff.mp (top_unique (finiteOn_ideal hs (fun _ ha => (h.2 _ ha).ge)))

/-- On a positive part of the source, a Katětov reduction gives an
orthogonal image. Extend the map constantly off that part. -/
theorem image_of_reduction {w : Set ℕ} (sub : w ⊆ u) (pos : ¬ InIdeal B w)
    (red : ∀ s, InIdeal A s → InIdeal B (w ∩ f ⁻¹' s)) :
    ∃ g, DiagonalImage A B u g := by
  classical
  let g : ℕ → ℕ := fun n => if n ∈ w then f n else 0
  refine ⟨g,image_infinite_iff.mpr ?_,fun a ha => image_finite ?_⟩
  · rintro ⟨F,hF,h⟩
    refine pos ((h.union (red F (inIdeal_of_finite _ hF))).mono ?_)
    intro n hn
    by_cases m : f n ∈ F
    · exact Or.inr ⟨hn,m⟩
    exact Or.inl ⟨sub hn,mem_univ _,by simpa [g,hn] using m⟩
  refine ⟨{0},finite_singleton _,(red _ (inIdeal_of_mem ha)).mono ?_⟩
  rintro n ⟨_,h,hn⟩
  by_cases m : n ∈ w
  · exact ⟨m,by simpa [g,m] using h⟩
  exact (hn (by simp [g,m])).elim

/-- Bad fibres meet each generator finitely. Maximality is used exactly
to make their union of *indices* finite. -/
theorem DiagonalImage.local_reduction (h : DiagonalImage A B u f) (ha : MAD A) :
    ∃ w ⊆ u, ¬ InIdeal B w ∧ ∀ s, InIdeal A s → InIdeal B (w ∩ f ⁻¹' s) := by
  let E := {n : ℕ | ¬ InIdeal B (u ∩ f ⁻¹' {n})}
  have fin : E.Finite := by
    by_contra n
    obtain ⟨a,ma,inf⟩ := ha.2 E n
    obtain ⟨F,hF,h'⟩ := h.small (inIdeal_of_mem ma)
    apply inf
    refine hF.subset (fun m hm => ?_)
    by_contra out
    refine hm.1 (h'.mono ?_)
    rintro i ⟨hi,eq⟩
    have eq' : f i = m := eq
    exact ⟨hi,show f i ∈ a \ F from eq'.symm ▸ (show m ∈ a \ F from ⟨hm.2,out⟩)⟩
  let w := u \ f ⁻¹' E
  have pos : ¬ InIdeal B w := by
    intro bad
    exact image_infinite_iff.mp h.1 ⟨E,fin,bad.mono (fun _ m => ⟨m.1,m.2.2⟩)⟩
  have small (F : Set ℕ) (hF : F.Finite) : InIdeal B (w ∩ f ⁻¹' F) := by
    induction F,hF using Set.Finite.induction_on with
    | empty => simpa using inIdeal_of_finite B (finite_empty (α := ℕ))
    | @insert n F _ _ ih =>
      have one : InIdeal B (w ∩ f ⁻¹' {n}) := by
        by_cases m : n ∈ E
        · refine inIdeal_of_finite _ (finite_empty.subset ?_)
          rintro i ⟨hi,eq⟩
          exact hi.2 (show f i ∈ E from (show f i = n from eq).symm ▸ m)
        exact (not_not.mp (show ¬ ¬ InIdeal B (u ∩ f ⁻¹' {n}) from m)).mono
          (fun _ h => ⟨h.1.1,h.2⟩)
      rw [← singleton_union,preimage_union,inter_union_distrib_left]
      exact one.union ih
  refine ⟨w,diff_subset,pos,fun s hs => ?_⟩
  obtain ⟨F,hF,h'⟩ := h.small hs
  refine (h'.union (small F hF)).mono ?_
  rintro n ⟨hw,hn⟩
  by_cases m : f n ∈ F
  · exact Or.inr ⟨hw,m⟩
  exact Or.inl ⟨hw.1,hn,m⟩

theorem image_iff_local_reduction (ha : MAD A) (B : Set (Set ℕ)) (u : Set ℕ) :
    (∃ f, DiagonalImage A B u f) ↔
      ∃ w ⊆ u, ¬ InIdeal B w ∧ ∃ f : ℕ → ℕ, ∀ s, InIdeal A s → InIdeal B (w ∩ f ⁻¹' s) := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨w,sub,pos,red⟩ := h.local_reduction ha
    exact ⟨w,sub,pos,f,red⟩
  rintro ⟨w,sub,pos,f,red⟩
  exact image_of_reduction sub pos red

theorem diagonal_iff (hb : ¬ InIdeal B univ)
    (hf : ∀ F : Set ℕ, F.Finite → InIdeal B (f ⁻¹' F)) :
    DiagonalImage A B univ f ↔ ∀ s, InIdeal A s → InIdeal B (f ⁻¹' s) := by
  constructor
  · intro h s hs
    obtain ⟨F,hF,h'⟩ := h.small hs
    refine (h'.union (hf F hF)).mono ?_
    intro n hn
    by_cases m : f n ∈ F
    · exact Or.inr m
    exact Or.inl ⟨mem_univ _,hn,m⟩
  intro red
  refine ⟨image_infinite_iff.mpr ?_,fun a ha => image_finite ?_⟩
  · rintro ⟨F,hF,h⟩
    refine hb ((h.union (hf F hF)).mono ?_)
    intro n hn
    by_cases m : f n ∈ F
    · exact Or.inr m
    exact Or.inl ⟨hn,mem_univ _,m⟩
  exact ⟨∅,finite_empty,(red _ (inIdeal_of_mem ha)).mono (fun _ hn => hn.2.1)⟩

theorem katetov_iff (A : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) :
    Katetov (generatedIdeal A) (generatedIdeal B) ↔
      ∃ f : ℕ → ℕ, (∀ F : Set ℕ, F.Finite → InIdeal B (f ⁻¹' F)) ∧ DiagonalImage A B univ f := by
  have pos := ideal_proper_of_infinite_ad hb
  constructor
  · rintro ⟨f,h⟩
    have sm : ∀ F : Set ℕ, F.Finite → InIdeal B (f ⁻¹' F) :=
      fun F fin => h F (inIdeal_of_finite _ fin)
    exact ⟨f,sm,(diagonal_iff pos sm).mpr h⟩
  rintro ⟨f,sm,h⟩
  exact ⟨f,(diagonal_iff pos sm).mp h⟩

theorem katetovBlass_iff (A : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) :
    KatetovBlass (generatedIdeal A) (generatedIdeal B) ↔
      ∃ f : ℕ → ℕ, FiniteToOne f ∧ DiagonalImage A B univ f := by
  have iff (f : ℕ → ℕ) (hf : FiniteToOne f) :=
    diagonal_iff (A := A) (f := f) (ideal_proper_of_infinite_ad hb)
      (fun _ fin => inIdeal_of_finite _ (hf _ fin))
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,(iff f hf).mpr h⟩
  rintro ⟨f,hf,h⟩
  exact ⟨f,hf,(iff f hf).mp h⟩

end InfinitaryCombinatorics.Forcing.MadMathias
