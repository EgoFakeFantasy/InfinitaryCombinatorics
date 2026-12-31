import Formalizations.UniversalNull.StoneLabels
import Formalizations.UniversalNull.ForestStepForcing

/-! The source is the actual finite product of a given forcing preorder. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set MeasureTheory SamplerState InfinitaryCombinatorics.Forcing
open scoped InfinitaryCombinatorics.Forcing

variable {P ι : Type*} [Preorder P]
abbrev SpaceOf (P : Type*) [Preorder P] := Point (Completion P)

def conditionRows (p : ι → P) : Rows (SpaceOf P) ι :=
  ⟨fun i => stoneLabel (cone (p i)),fun i => point_of_pos (cone_pos (p i))⟩

theorem condition_rows_dense (t : Rows (SpaceOf P) ι) : ∃ p, conditionRows p ≤ t := by
  have each (i : ι) : ∃ p : P, stoneLabel (cone p) ≤ t.val i := by
    obtain ⟨r,e⟩ := label_onto (t.val i)
    have h : r ≠ ⊥ := by
      intro eq
      obtain ⟨x,hx⟩ := t.property i
      rw [← e,eq] at hx
      change x ⊥ at hx
      rw [map_bot] at hx
      exact hx
    obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ h
    exact ⟨p,by rw [← e]; exact (trace_le _ _).mpr le⟩
  choose p hp using each
  exact ⟨p,hp⟩

theorem condition_rows_compat (p q : ι → P) :
    Compatible (conditionRows p) (conditionRows q) ↔ Compatible p q := by
  have mono : Monotone (conditionRows (ι := ι) (P := P)) :=
    fun _ _ h i => (trace_le _ _).mpr (cone_mono (h i))
  constructor
  · rintro ⟨r,h,k⟩
    obtain ⟨t,le⟩ := condition_rows_dense r
    have each (i : ι) : Compatible (p i) (q i) := by
      have l : cone (t i) ≤ cone (p i) := (trace_le _ _).mp ((le.trans h) i)
      have m : cone (t i) ≤ cone (q i) := (trace_le _ _).mp ((le.trans k) i)
      exact cone_compat.mp fun e => cone_pos _ (bot_unique ((le_inf l m).trans_eq e))
    choose z hz using each
    exact ⟨z,fun i => (hz i).1,fun i => (hz i).2⟩
  rintro ⟨z,h,k⟩
  exact ⟨conditionRows z,mono h,mono k⟩

theorem product_rows :
    ∃ e : Completion (ι → P) ≃o Completion (Rows (SpaceOf P) ι),
      ∀ p, e (cone p) = cone (conditionRows p) := by
  have dense (x : Completion (Rows (SpaceOf P) ι)) :
      spanned (fun p => cone (conditionRows p)) x := by
    apply span_of_dense
    intro y hy
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := cone_dense.2 _ hy
    obtain ⟨p,hp⟩ := condition_rows_dense t
    exact ⟨p,cone_pos _,(cone_mono hp).trans ht⟩
  obtain ⟨f,eq,_,onto⟩ := fixed_compare (cone (P := ι → P)) (fun p => cone (conditionRows p))
    (fun _ : Unit => OrderIso.refl _) cone_span (fun _ _ => rfl) (fun x _ => dense x)
    (fun p q => by
      rw [disjoint_iff,disjoint_iff]
      exact not_iff_not.mp (cone_compat.trans ((condition_rows_compat p q).trans cone_compat.symm)))
  exact ⟨OrderIso.ofSurjective f (fun x => (onto x).mpr fun _ => rfl),eq⟩

variable [Nonempty P] [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

theorem forcing_fixed_preorder :
    ∃ e : Completion (Step (SpaceOf P) (inputs b a ι)) ≃o Full b a (SpaceOf P) ι,
    ∃ f : Completion (ι → P) ↪o Completion (Step (SpaceOf P) (inputs b a ι)),
      (∀ p, e (cone p) = p.value) ∧ (∀ t, e (f (cone t)) = sampleVal b a (conditionRows t).val) ∧
      (∀ s, f (sSup s) = sSup (f '' s)) ∧
      ∀ x, x ∈ range f ↔ fixedEvent b a hb ha (e x) := by
  obtain ⟨l,hl⟩ := product_rows (P := P) (ι := ι)
  obtain ⟨e,j,he,hj,js,jr⟩ := forcing_fixed (Z := SpaceOf P) (ι := ι) b a hb ha
  refine ⟨e,l.toOrderEmbedding.trans j,he,fun t => ?_,fun s => ?_,fun x => ?_⟩
  · change e (j (l (cone t))) = _
    rw [hl,hj]
  · change j (l (sSup s)) = sSup ((j ∘ l) '' s)
    rw [map_sSup,js,image_image]
    rfl
  rw [← jr]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨l p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨l.symm p,congrArg j (l.apply_symm_apply _)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
