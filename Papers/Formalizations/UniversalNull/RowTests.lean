import Formalizations.UniversalNull.MountedReadings
import Formalizations.UniversalNull.PinMassMeasurable

/-! A cone test needs one simultaneous tuple of labels. The tuple is
chosen for this test only. No point realizes the entire generic filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

theorem cone_values {P : Type u} [Preorder P] {f g : Point (Completion P) → ℝ≥0∞}
    (cf : Continuous f) (cg : Continuous g)
    (dense : ∀ p : P, ∃ q ≤ p, ∀ x : Point (Completion P), x (cone q) → f x = g x) :
    f = g := by
  funext x
  by_contra no
  have op : IsOpen {y | f y ≠ g y} := (isClosed_eq cf cg).isOpen_compl
  obtain ⟨a,ha,t⟩ := op x no
  have n : a ≠ ⊥ := by
    rintro rfl
    simp [traceSet] at ha
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ n
  obtain ⟨q,b,eq⟩ := dense p
  obtain ⟨y,h⟩ := point_of_pos (cone_pos q)
  exact t ((trace_le _ _).mpr ((cone_mono b).trans l) h) (eq y h)

theorem pin_values [Nonempty Z] (f : I ↪ J) (p : Rows Z I)
    (q : Rows Z J) (x : Point (RowBA Z J)) (hx : x (cone q)) :
    ∃ z : J → Z, (∀ j, z j ∈ (q.val j).val) ∧
      (x (rowsMap f (cone p)) ↔ ∀ i, z (f i) ∈ (p.val i).val) := by
  classical
  rw [rows_cone]
  by_cases yes : x (cone (fillRow f p))
  · have ne : cone q ⊓ cone (fillRow f p) ≠ ⊥ := by
      have h : x (cone q ⊓ cone (fillRow f p)) := by rw [InfHomClass.map_inf]; exact ⟨hx,yes⟩
      intro n
      rw [n,BotHomClass.map_bot] at h
      exact h
    obtain ⟨r,rq,rp⟩ := cone_compat.mp ne
    choose z hz using r.property
    exact ⟨z,fun j => rq j (hz j),iff_of_true yes fun i =>
      (fill_le _ _ _).mp rp i (hz _)⟩
  choose z hz using q.property
  by_contra no
  apply yes
  apply (trace_le _ _).mpr _ hx
  apply cone_mono
  apply (fill_le _ _ _).mpr
  intro i a ha
  let w := Function.update z (f i) a
  have hw : ∀ j, w j ∈ (q.val j).val := by
    intro j
    by_cases eq : j = f i
    · subst j
      rw [show w (f i) = a from Function.update_self _ _ _]
      exact ha
    simpa [w,eq] using hz j
  have h : ∀ i, w (f i) ∈ (p.val i).val := by
    by_contra n
    exact no ⟨w,hw,iff_of_false yes n⟩
  simpa [w] using h i

theorem row_inter (p q : Rows Z I) :
    cone p ⊓ cone q = ⊥ ∨ ∃ r : Rows Z I, cone p ⊓ cone q = cone r := by
  by_cases h : cone p ⊓ cone q = ⊥
  · exact Or.inl h
  obtain ⟨v,hp,hq⟩ := cone_compat.mp h
  let r : Rows Z I := ⟨fun i => ⟨_,(p.val i).property.inter (q.val i).property⟩,by
    intro i
    obtain ⟨x,hx⟩ := v.property i
    exact ⟨x,hp i hx,hq i hx⟩⟩
  exact Or.inr ⟨r,le_antisymm (cone_pair fun _ a b =>
    cone_mono fun i _ h => ⟨a i h,b i h⟩)
    (le_inf (cone_mono fun _ => inter_subset_left) (cone_mono fun _ => inter_subset_right))⟩

theorem row_top [Nonempty Z] : cone (rowUnit Z I) = ⊤ := by
  apply top_unique
  apply (cone_span _).2
  rintro _ ⟨_,p,rfl⟩
  exact cone_mono fun _ => subset_univ _

theorem compact_keys [Finite I] [Finite J] (c : I → Cell) (d : ℕ → Cell) (u : J → Cell) :
    ∃ K : Set Input, IsCompact K ∧ (∀ i, cyl (c i) ⊆ K) ∧
      ∀ y ∈ rectangle u, ∀ j, rekey d (y j) ∈ K := by
  let S := range (fun i => (c i).2.1) ∪ range (fun j => (d (u j).2.1).2.1)
  have h : S.Finite := (finite_range _).union (finite_range _)
  refine ⟨S ×ˢ univ,h.isCompact.prod isCompact_univ,?_,?_⟩
  · intro i y hy
    exact ⟨Or.inl ⟨i,(key_of_mem hy).symm⟩,mem_univ _⟩
  intro y hy j
  refine ⟨Or.inr ⟨j,?_⟩,mem_univ _⟩
  change (d (u j).2.1).2.1 = (d (y j).1).2.1
  rw [key_of_mem (hy j (mem_univ _))]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
