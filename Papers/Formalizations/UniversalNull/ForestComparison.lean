import Formalizations.UniversalNull.ForestFixedAlgebra

/-! Comparison of a presented Boolean completion with the fixed algebra
of a complete Boolean algebra. Families of automorphisms need not be countable. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set

section
variable {A B P G : Type*} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
  (j : P → A) (k : P → B) (r : G → B ≃o B)

def spanned (j : P → A) (x : A) := IsLUB {q | q ≤ x ∧ ∃ t, j t = q} x

def extendRows (x : A) : B := ⨆ t, ⨆ (_ : j t ≤ x), k t

theorem spanned_test {x y : A} (h : spanned j (x ⊓ yᶜ)) :
    x ≤ y ↔ ∀ t, Disjoint (j t) y → Disjoint (j t) x := by
  refine ⟨fun h _ ht => ht.mono_right h,fun e => disjoint_compl_right_iff.mp
    (disjoint_iff.mpr (le_bot_iff.mp (h.2 ?_)))⟩
  rintro _ ⟨le,t,rfl⟩
  have d := e t ((disjoint_compl_left).mono_left (le.trans inf_le_right))
  exact d (le_refl _) (le.trans inf_le_left)

theorem span_disjoint (x : A) (h : spanned j x) (a : A) :
    Disjoint a x ↔ ∀ t, j t ≤ x → Disjoint a (j t) := by
  refine ⟨fun d _ le => d.mono_right le, fun e => ?_⟩
  apply Disjoint.symm
  rw [← le_compl_iff_disjoint_right]
  apply h.2
  rintro _ ⟨le,t,rfl⟩
  exact le_compl_iff_disjoint_right.mpr (e t le).symm

theorem rows_fixed (fk : ∀ t g, r g (k t) = k t) (x : A) (g : G) :
    r g (extendRows j k x) = extendRows j k x := by
  simp only [extendRows,map_iSup,fk]

theorem fixed_compare (dens : ∀ x, spanned j x)
    (fk : ∀ t g, r g (k t) = k t)
    (gen : ∀ x, (∀ g, r g x = x) → spanned k x)
    (comp : ∀ t u, Disjoint (k t) (k u) ↔ Disjoint (j t) (j u)) :
    ∃ f : A ↪o B, (∀ t, f (j t) = k t) ∧
      (∀ s, f (sSup s) = sSup (f '' s)) ∧
      (∀ x, x ∈ range f ↔ ∀ g, r g x = x) := by
  have test (t) (x : A) : Disjoint (k t) (extendRows j k x) ↔ Disjoint (j t) x := by
    simp only [extendRows,disjoint_iSup_iff,comp,span_disjoint j x (dens x) (j t)]
  have le {x y : B} (hx : ∀ g, r g x = x) (hy : ∀ g, r g y = y) :
      x ≤ y ↔ ∀ t, Disjoint (k t) y → Disjoint (k t) x := by
    apply spanned_test
    apply gen
    intro g
    rw [map_inf,map_compl',hx,hy]
  have fx := rows_fixed j k r fk
  have ord (x y : A) : extendRows j k x ≤ extendRows j k y ↔ x ≤ y := by
    rw [le (fx x) (fx y),spanned_test j (dens (x ⊓ yᶜ))]
    simp only [test]
  let f : A ↪o B := ⟨⟨extendRows j k,fun x y e =>
      le_antisymm ((ord x y).mp e.le) ((ord y x).mp e.ge)⟩,ord _ _⟩
  have val (t) : f (j t) = k t := by
    apply le_antisymm
    · apply (le (fx _) (fk t)).mpr
      intro u hu
      exact (test u _).mpr ((comp u t).mp hu)
    apply (le (fk t) (fx _)).mpr
    intro u hu
    exact (comp u t).mpr ((test u _).mp hu)
  have onto (y : B) (hy : ∀ g, r g y = y) : y ∈ range f := by
    let x := ⨆ t, ⨆ (_ : k t ≤ y), j t
    refine ⟨x,le_antisymm ((le (fx x) hy).mpr ?_) ((gen y hy).2 ?_)⟩
    · intro t h
      apply (test t x).mpr
      simp only [x,disjoint_iSup_iff]
      exact fun u hu => (comp t u).mp (h.mono_right hu)
    rintro _ ⟨hu,u,rfl⟩
    rw [← val u]
    exact f.monotone (le_iSup₂_of_le u hu le_rfl)
  refine ⟨f,val,fun s => ?_,fun x => ⟨?_,onto x⟩⟩
  · have fix : ∀ g, r g (sSup (f '' s)) = sSup (f '' s) := by
      intro g
      rw [map_sSup]
      congr 1
      rw [image_image]
      exact image_congr fun i _ => fx i g
    obtain ⟨w,hw⟩ := onto _ fix
    rw [← hw]
    apply le_antisymm
    · apply f.monotone
      apply sSup_le
      intro x hx
      exact f.le_iff_le.mp (hw.symm ▸ (le_sSup (s := f '' s) (mem_image_of_mem f hx)) : f x ≤ f w)
    rw [hw]
    apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact f.monotone (le_sSup hx)
  rintro ⟨x,rfl⟩
  exact fx x
end


open MeasureTheory KeyFiltration
variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable [CompactSpace Z] [Nonempty Z]

/-- The finite product of the clopen-label forcings, in any complete
presentation by dense rectangles, embeds completely with exactly the fixed range. -/
theorem sample_completion {A : Type*} [CompleteBooleanAlgebra A]
    (j : (ι → Label Z) → A) (dense : ∀ x, spanned j x)
    (prod : ∀ t u, j t ⊓ j u ≠ ⊥ ↔ compatibleRows t u) :
    letI := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
    ∃ f : A ↪o Full b a Z ι, (∀ t, f (j t) = sampleVal b a t) ∧
      (∀ s, f (sSup s) = sSup (f '' s)) ∧
      (∀ x, x ∈ range f ↔ fixedEvent b a hb ha x) := by
  letI := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
  apply fixed_compare j (sampleVal b a) (diagonalIso b a hb ha) dense
    (fun t => sample_fixed b a hb ha t) (fun x h => (fixed_lub b a hb ha x).mp h)
  intro t u
  rw [disjoint_iff,disjoint_iff]
  exact not_iff_not.mp ((sample_compatible b a hb ha t u).trans (prod t u).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
