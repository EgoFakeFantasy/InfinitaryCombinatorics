import Formalizations.UniversalNull.ForestComparison
import InfinitaryCombinatorics.Forcing.Completion

/-! Use the library forcing completion, with no ambient completion parameters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set MeasureTheory Filter InfinitaryCombinatorics.Forcing
open scoped InfinitaryCombinatorics.Forcing

theorem span_of_dense {P B : Type*} [CompleteBooleanAlgebra B] {j : P → B}
    (h : ∀ x : B, x ≠ ⊥ → ∃ t, j t ≠ ⊥ ∧ j t ≤ x) (x : B) : spanned j x := by
  refine ⟨fun _ a => a.1,?_⟩
  intro y hy
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra no
  obtain ⟨t,ht,le⟩ := h _ no
  have k : j t ≤ y := hy ⟨le.trans inf_le_left,t,rfl⟩
  exact ht (bot_unique ((le_inf k (le.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem cone_span {P : Type*} [Preorder P] (x : Completion P) : spanned cone x := by
  apply span_of_dense
  intro y hy
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 y hy
  exact ⟨p,cone_pos _,hp⟩

variable {Z ι : Type*} [TopologicalSpace Z]

abbrev Rows (Z ι : Type*) [TopologicalSpace Z] :=
  {t : ι → Label Z // ∀ i, (t i).val.Nonempty}

open Classical in
def rowCone (t : ι → Label Z) : Completion (Rows Z ι) :=
  if h : ∀ i, (t i).val.Nonempty then cone ⟨t,h⟩ else ⊥

theorem row_eq (p : Rows Z ι) : rowCone p.val = cone p := by
  simp [rowCone,p.property]

theorem row_span (x : Completion (Rows Z ι)) : spanned rowCone x := by
  apply span_of_dense
  intro y hy
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 y hy
  exact ⟨p.val,by rw [row_eq]; exact cone_pos _,by rw [row_eq]; exact hp⟩

theorem row_compat (t u : ι → Label Z) :
    rowCone t ⊓ rowCone u ≠ ⊥ ↔ compatibleRows t u := by
  classical
  constructor
  · intro h
    unfold rowCone at h
    split at h
    · split at h
      · obtain ⟨p,pt,pu⟩ := cone_compat.mp h
        intro i
        obtain ⟨z,hz⟩ := p.property i
        exact ⟨z,pt i hz,pu i hz⟩
      · simp at h
    · simp at h
  intro h
  have a : ∀ i, (t i).val.Nonempty := fun i => (h i).mono inter_subset_left
  have d : ∀ i, (u i).val.Nonempty := fun i => (h i).mono inter_subset_right
  rw [rowCone,rowCone,dif_pos a,dif_pos d,cone_compat]
  let p : Rows Z ι := ⟨fun i => ⟨_,(t i).property.inter (u i).property⟩,h⟩
  exact ⟨p,fun _ => inter_subset_left,fun _ => inter_subset_right⟩

variable [Fintype ι] [CompactSpace Z] [Nonempty Z]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

theorem product_fixed :
    letI := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
    ∃ f : Completion (Rows Z ι) ↪o Full b a Z ι, (∀ p, f (cone p) = sampleVal b a p.val) ∧
      (∀ s, f (sSup s) = sSup (f '' s)) ∧
      (∀ x, x ∈ range f ↔ fixedEvent b a hb ha x) := by
  letI := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨f,e,s,r⟩ := sample_completion (Z := Z) (ι := ι) b a hb ha rowCone row_span row_compat
  exact ⟨f,fun p => by rw [← row_eq p,e],s,r⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
