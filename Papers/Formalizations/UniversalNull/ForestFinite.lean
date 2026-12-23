import Formalizations.UniversalNull.ForestOption

/-! Transport extraction across reindexing and induct over finite types. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory

variable {Z : Type*} [TopologicalSpace Z] {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]

theorem reindex_ae (e : ι ≃ ι') {p : (ι' → Input) → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂inputs b a ι', p y) ↔ ∀ᵐ y ∂inputs b a ι, p (fun j => y (e.symm j)) := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : ι' => Input) e
  have eq : (inputs b a ι).map f = inputs b a ι' :=
    Measure.pi_map_piCongrLeft e (fun _ => law b a)
  have ev (y) : f y = fun j => y (e.symm j) := by
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι' => Input) e y i
  rw [← eq,ae_map_iff f.measurable.aemeasurable hp]
  simp_rw [ev]

theorem extract_equiv (e : ι ≃ ι') (C : ι' → Cell) (P : Set Input)
    (ex : Extract Z (inputs b a ι) (C ∘ e) P) {κ : Type*} [Fintype κ]
    (r : κ → Cell) (hr : P = support r) : Extract Z (inputs b a ι') C P := by
  subst P
  let f := fun y : ι → Input => fun j => y (e.symm j)
  have rect (y : ι → Input) : f y ∈ rectangle C ↔ y ∈ rectangle (C ∘ e) := by
    constructor
    · intro h i _
      have a := h (e i) (mem_univ _)
      simpa [f] using a
    intro h j _
    simpa [f] using h (e.symm j) (mem_univ _)
  intro E me inv hit
  let K := {w : World Z × (ι → Input) | (w.1,f w.2) ∈ E}
  have mf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
  have mk : MeasurableSet K := (measurable_fst.prodMk (mf.comp measurable_snd)) me
  have stable : Stable (inputs b a ι) (C ∘ e) (support r) K := by
    intro g fix
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_curry_iff.mp (inv g fix)] with x hx
    have eq : (inputs b a ι).map f = inputs b a ι' := by
      have ef : f = MeasurableEquiv.piCongrLeft (fun _ : ι' => Input) e := by
        funext y j
        obtain ⟨i,rfl⟩ := e.surjective j
        simp [f,MeasurableEquiv.piCongrLeft_apply_apply]
      rw [ef]
      exact Measure.pi_map_piCongrLeft e (fun _ => law b a)
    rw [← eq] at hx
    filter_upwards [ae_of_ae_map mf.aemeasurable hx] with y hy
    exact fun h k => hy ((rect y).mpr h) ((rect _).mpr k)
  have h : ∃ᶠ w in orderFilter Z (inputs b a ι), w.2 ∈ rectangle (C ∘ e) ∧ w ∈ K := by
    intro no
    apply hit
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_curry_iff.mp no] with x hx
    have mc : MeasurableSet (rectangle C) := MeasurableSet.univ_pi fun i => cyl_measurable _
    apply (reindex_ae b a e (p := fun y => ¬(y ∈ rectangle C ∧ (x,y) ∈ E))
      (mc.inter (measurable_prodMk_left me)).compl).mpr
    exact hx.mono fun y hy a => hy ⟨(rect y).mp a.1,a.2⟩
  obtain ⟨_,⟨p,t,rfl,hp,ht⟩,le⟩ := ex K mk stable h
  let W := zone C (support r) p (t ∘ e.symm)
  have hw : Basic C (support r) W := ⟨_,_,rfl,hp,fun _ => ht _⟩
  refine ⟨W,hw,eventually_curry_iff.mpr ?_⟩
  filter_upwards [eventually_curry_iff.mp le] with x hx
  have hm : MeasurableSet {y | (x,y) ∈ W → (x,y) ∈ E} := by
    simp only [imp_iff_not_or]
    exact (measurable_prodMk_left hw.measurable).compl.union (measurable_prodMk_left me)
  apply (reindex_ae b a e hm).mpr
  filter_upwards [hx] with y hy
  intro w
  apply hy
  refine ⟨w.1,(rect y).mp w.2.1,fun i => ?_⟩
  simpa [Function.comp] using w.2.2 (e i)

variable [CompactSpace Z] [Nonempty Z] (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
include hb ha

theorem finite_extract (C : ι → Cell) (κ : Type) [Fintype κ] (r : κ → Cell)
    (hc : Apart C) (dis : Disjoint (support r) (support C)) :
    Extract Z (inputs b a ι) C (support r) := by
  refine Fintype.induction_empty_option (P := fun α => ∀ (D : α → Cell)
    (τ : Type) [Fintype τ] (p : τ → Cell), Apart D → Disjoint (support p) (support D) →
      Extract Z (inputs b a α) D (support p)) ?_ ?_ ?_ ι C κ r hc dis
  · intro α β _ e ih D τ _ p apart sep
    let := Fintype.ofEquiv β e.symm
    have small : support (D ∘ e) ⊆ support D := by
      intro z hz
      obtain ⟨i,h⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨e i,h⟩
    have ac : Apart (D ∘ e) := fun _ _ ne => apart (e.injective.ne ne)
    exact extract_equiv b a e D (support p) (ih _ τ p ac (sep.mono_right small)) p rfl
  · intro D τ _ p _ _
    exact extract_empty
  · intro α _ ih D τ _ p apart sep
    exact extract_option b a hb ha (fun c r => ih c (Option τ) r) D p apart sep

/-- The order-theoretic invariant-event characterization on a finite
tuple of moving inputs, including the empty tuple. -/
theorem fixed_many {E : Set (World Z × (ι → Input))} (hE : MeasurableSet E) :
    (∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
      (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E) ↔
    Generated (residual (World Z)) (inputs b a ι) rectangle labels E := by
  obtain ⟨c,hc,_⟩ := prescribed (fun _ : ι => 0)
  let r : Empty → Cell := isEmptyElim
  have empty : support r = ∅ := by ext z; simp [support]
  have ex := finite_extract (Z := Z) b a hb ha c Empty r hc (by simp [empty])
  refine fixed_of_local_extraction b a hb ha hc ?_ hE
  intro U hu inv pos
  have stable : Stable (inputs b a ι) c (support r) U := by
    intro g _
    apply eventually_curry_iff.mpr
    exact (inv g).mono fun _ e => e.mono fun _ h _ _ => h
  have hit : ∃ᶠ w in orderFilter Z (inputs b a ι), w.2 ∈ rectangle c ∧ w ∈ U := by
    intro off
    apply pos
    filter_upwards [eventually_curry_iff.mp off] with x hx
    exact not_not.mpr (compl_mem_ae_iff.mp hx)
  obtain ⟨_,⟨p,t,rfl,_,ht⟩,le⟩ := ex _ hu stable hit
  refine ⟨t,ht,?_⟩
  filter_upwards [eventually_curry_iff.mp le] with x hx
  filter_upwards [hx] with y hy
  exact fun a b => hy ⟨by simp [guardOn,empty],a,b⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
