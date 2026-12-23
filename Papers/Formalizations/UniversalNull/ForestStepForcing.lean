import Formalizations.UniversalNull.ForestProductCompletion

/-! Finite forest conditions with names coded by countably many open decisions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set MeasureTheory Filter InfinitaryCombinatorics.Forcing KeyFiltration DiagonalDensity
open scoped InfinitaryCombinatorics.Forcing

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
    (μ : Measure (ι → Input)) [IsProbabilityMeasure μ]

def domainOf (E : Set (World Z × (ι → Input))) :=
  {x | μ (Prod.mk x ⁻¹' E) ≠ 0}

theorem domain_meas {E : Set (World Z × (ι → Input))} (me : MeasurableSet E) :
    MeasurableSet (domainOf μ E) :=
  (measurableSet_eq_fun (measurable_measure_prodMk_left (ν := μ) me) measurable_const).compl

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem event_zero (E : Set (World Z × (ι → Input))) (me : MeasurableSet E) :
    event (orderFilter Z μ) E me = ⊥ ↔ ∀ᶠ x in residual (World Z), x ∉ domainOf μ E := by
  rw [← le_bot_iff]
  change event _ E me ≤ event (orderFilter Z μ) _ MeasurableSet.empty ↔ _
  rw [event_le,eventually_curry_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  change (∀ᵐ y ∂μ, y ∈ (Prod.mk x ⁻¹' E)ᶜ) ↔ ¬ μ (Prod.mk x ⁻¹' E) ≠ 0
  exact compl_mem_ae_iff.trans not_not.symm



theorem open_name (pos : ∀ c, 0 < μ.real (rectangle c))
    (E : Set (World Z × (ι → Input))) (me : MeasurableSet E) :
    ∃ u : (ι → Cell) → Set (World Z), ∃ op : ∀ c, IsOpen (u c),
      event (orderFilter Z μ) (decodeBoxes u) (measurable_decode op) = event _ E me := by
  have hm (c : ι → Cell) : MeasurableSet (heavy μ E c) :=
    measurableSet_lt measurable_const (mass_measurable me
      (MeasurableSet.pi countable_univ fun i _ => cyl_measurable (c i)))
  choose u op eq using fun c => (hm c).residualEq_isOpen
  refine ⟨u,op,Subtype.ext (Germ.coe_eq.mpr (eventually_curry_iff.mpr ?_))⟩
  filter_upwards [eventually_countable_forall.mpr (fun c => Filter.eventuallyEqSet_iff.mp (eq c))] with x hx
  filter_upwards [decode_exact μ pos me x] with y hy
  apply propext
  exact (eventually_congr (Eventually.of_forall fun n => (hx (boxesAt n y)).symm)).trans hy

structure Step (Z : Type*) [TopologicalSpace Z] (μ : Measure (ι → Input)) where
  base : Set (World Z)
  basic : base ∈ basics Z
  name : (ι → Cell) → Set (World Z)
  op : ∀ c, IsOpen (name c)
  positive : ∀ᶠ x in residual (World Z), x ∈ base → x ∈ domainOf μ (decodeBoxes name)

variable {μ}

def Step.value (p : Step Z μ) : events (orderFilter Z μ) :=
  event _ _ (((basic_open _ p.basic).measurableSet.preimage measurable_fst).inter (measurable_decode p.op))

instance : Preorder (Step Z μ) := Preorder.lift (fun p : Step Z μ => (p.base,p.value))

variable [CompactSpace Z]

omit [IsProbabilityMeasure μ] in
theorem Step.nonzero (p : Step Z μ) : p.value ≠ ⊥ := by
  intro h
  have off := (event_zero μ _ _).mp h
  obtain ⟨_,_,ne⟩ := p.basic
  obtain ⟨x,hx,zero,good⟩ := (dense_of_mem_residual (off.and p.positive)).inter_open_nonempty _
    (basic_open _ p.basic) ne
  apply good hx
  apply measure_mono_null _ (not_not.mp zero)
  exact fun _ hy => ⟨hx,hy⟩

omit [CompactSpace Z] in
theorem step_below (pos : ∀ c, 0 < μ.real (rectangle c))
    (p : events (orderFilter Z μ)) (hp : p ≠ ⊥)
    (W : Set (World Z)) (op : IsOpen W)
    (sub : p ≤ event _ _ (op.measurableSet.preimage measurable_fst)) :
    ∃ q : Step Z μ, q.base ⊆ W ∧ q.value ≤ p := by
  obtain ⟨E,me,rfl⟩ := event_rep _ p
  obtain ⟨u,hu,e⟩ := open_name μ pos E me
  rw [← e] at hp sub ⊢
  have oft : ∃ᶠ x in residual (World Z), x ∈ domainOf μ (decodeBoxes u) :=
    fun h => hp ((event_zero μ _ _).mpr h)
  obtain ⟨V,hv,ev⟩ := (domain_meas μ (measurable_decode hu)).residualEq_isOpen
  obtain ⟨x,hx,ex,sx⟩ := (oft.and_eventually ((Filter.eventuallyEqSet_iff.mp ev).and
    (eventually_curry_iff.mp ((event_le _).mp sub)))).exists
  have hw : x ∈ W := by
    by_contra no
    apply hx
    apply compl_mem_ae_iff.mp
    exact sx.mono fun _ h a => no (h a)
  obtain ⟨B,hB,inc⟩ := basic_dense _ (hv.inter op) ⟨x,ex.mp hx,hw⟩
  let q : Step Z μ := ⟨B,hB,u,hu,(Filter.eventuallyEqSet_iff.mp ev).mono
    fun _ h b => h.mpr (inc b).1⟩
  exact ⟨q,inc.trans inter_subset_right,inf_le_right (a := event (orderFilter Z μ) _
    ((basic_open _ hB).measurableSet.preimage measurable_fst))⟩


theorem step_compat (pos : ∀ c, 0 < μ.real (rectangle c)) (p q : Step Z μ) :
    p.value ⊓ q.value ≠ ⊥ ↔ Compatible p q := by
  constructor
  · intro h
    have op := (basic_open _ p.basic).inter (basic_open _ q.basic)
    obtain ⟨r,base,val⟩ := step_below pos _ h _ op (by
      apply (event_le _ (hs := (((basic_open _ p.basic).measurableSet.preimage measurable_fst).inter
        (measurable_decode p.op)).inter (((basic_open _ q.basic).measurableSet.preimage measurable_fst).inter
        (measurable_decode q.op)))).mpr
      exact Eventually.of_forall fun _ a => ⟨a.1.1,a.2.1⟩)
    exact ⟨r,⟨base.trans inter_subset_left,val.trans inf_le_left⟩,
      ⟨base.trans inter_subset_right,val.trans inf_le_right⟩⟩
  rintro ⟨r,rp,rq⟩ e
  exact r.nonzero (bot_unique ((le_inf rp.2 rq.2).trans_eq e))

theorem step_completion [Nonempty Z] (pos : ∀ c, 0 < μ.real (rectangle c)) :
    ∃ e : Completion (Step Z μ) ≃o events (orderFilter Z μ), ∀ p, e (cone p) = p.value := by
  letI := sectionBA (Z := Z) μ pos
  have dense : ∀ x, spanned (Step.value (Z := Z) (μ := μ)) x := by
    apply span_of_dense
    intro x hx
    obtain ⟨q,_,le⟩ := step_below pos x hx univ isOpen_univ (by exact le_top)
    exact ⟨q,q.nonzero,le⟩
  obtain ⟨f,hf,_,onto⟩ := fixed_compare (cone (P := Step Z μ)) Step.value
    (fun _ : Unit => OrderIso.refl _) cone_span (fun _ _ => rfl) (fun x _ => dense x) (by
      intro t u
      rw [disjoint_iff,disjoint_iff]
      exact not_iff_not.mp ((step_compat pos t u).trans cone_compat.symm))
  have surj : Function.Surjective f := fun x => (onto x).mpr fun _ => rfl
  exact ⟨OrderIso.ofSurjective f surj,hf⟩


variable [Nonempty Z] (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

/-- A comparison between the two library forcing completions. The chart e
is specified on every forcing condition, and the fixed test acts on its values. -/
theorem forcing_fixed :
    ∃ e : Completion (Step Z (inputs b a ι)) ≃o Full b a Z ι,
    ∃ f : Completion (Rows Z ι) ↪o Completion (Step Z (inputs b a ι)),
      (∀ p, e (cone p) = p.value) ∧ (∀ t, e (f (cone t)) = sampleVal b a t.val) ∧
      (∀ s, f (sSup s) = sSup (f '' s)) ∧
      ∀ x, x ∈ range f ↔ fixedEvent b a hb ha (e x) := by
  letI := sectionBA (Z := Z) (inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨e,he⟩ := step_completion (Z := Z) (μ := inputs b a ι) (rectangle_pos b a hb ha)
  obtain ⟨j,hj,js,jr⟩ := product_fixed (Z := Z) (ι := ι) b a hb ha
  refine ⟨e,j.trans e.symm.toOrderEmbedding,he,fun t => ?_,fun s => ?_,fun x => ?_⟩
  · change e (e.symm (j (cone t))) = _
    rw [e.apply_symm_apply,hj]
  · change e.symm (j (sSup s)) = sSup ((e.symm ∘ j) '' s)
    rw [js,map_sSup,image_image]
    rfl
  rw [← jr]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,(e.apply_symm_apply (j p)).symm⟩
  rintro ⟨p,hp⟩
  exact ⟨p,e.symm_apply_eq.mpr hp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
