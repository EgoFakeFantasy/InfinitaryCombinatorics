import Formalizations.UniversalNull.ForestEvents
import Formalizations.UniversalNull.ForestFinite

/-! Diagonal automorphisms and the fixed subalgebra of the completed event forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set KeyFiltration DiagonalDensity

variable {S : Type*} [MeasurableSpace S] {L : Filter S}

def inverseEvent (f : S → S) (m : Measurable f) (h : Tendsto f L L) (p : events L) :
    events L := ⟨p.val.compTendsto f h, by
  obtain ⟨s,hs,rfl⟩ := event_rep L p
  exact ⟨f ⁻¹' s,m hs,rfl⟩⟩

theorem inverse_mono (f : S → S) (m : Measurable f) (h : Tendsto f L L) :
    Monotone (inverseEvent f m h) := by
  intro p q hp
  obtain ⟨s,hs,rfl⟩ := event_rep L p
  obtain ⟨t,ht,rfl⟩ := event_rep L q
  exact h.eventually ((event_le L).mp hp)

variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι]
    (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

abbrev Full (Z ι : Type*) [TopologicalSpace Z] [Fintype ι] :=
  events (orderFilter Z (inputs b a ι))

def diag (g : Move) (p : World Z × (ι → Input)) := (g • p.1,fun i => g • p.2 i)

omit [Fintype ι] in
theorem diag_m (g : Move) : Measurable (diag (Z := Z) (ι := ι) g) :=
  ((continuous_move g).measurable.comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_move g).comp ((measurable_pi_apply i).comp measurable_snd))

include hb ha in
theorem diag_ns (g : Move) : Tendsto (diag g) (orderFilter Z (inputs b a ι))
    (orderFilter Z (inputs b a ι)) := by
  apply tendsto_def.mpr
  intro U h
  apply eventually_curry_iff.mpr
  have nx := tendsto_residual_of_isOpenMap (continuous_move (Z := Z) g) (open_move g)
  filter_upwards [nx.eventually (eventually_curry_iff.mp h)] with x hx
  exact (nonsingular_many b a hb ha g).eventually hx

def shift (g : Move) : Full b a Z ι → Full b a Z ι :=
  inverseEvent (diag g) (diag_m g) (diag_ns b a hb ha g)

theorem shift_inv (g : Move) (p : Full b a Z ι) :
    shift b a hb ha g⁻¹ (shift b a hb ha g p) = p := by
  obtain ⟨s,hs,rfl⟩ := event_rep _ p
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro w
  change (diag g (diag g⁻¹ w) ∈ s) = (w ∈ s)
  simp [diag]

def diagonalIso (g : Move) : Full b a Z ι ≃o Full b a Z ι :=
  OrderIso.ofHomInv
    ⟨shift b a hb ha g,inverse_mono _ _ _⟩
    ⟨shift b a hb ha g⁻¹,inverse_mono _ _ _⟩
    (by apply OrderHom.ext; funext p; have h := shift_inv b a hb ha g⁻¹ p; rw [inv_inv] at h; exact h)
    (by apply OrderHom.ext; funext p; exact shift_inv b a hb ha g p)

def sampleVal (t : ι → Label Z) : Full b a Z ι := event _ _ (measurable_reads t)

def fixedEvent (p : Full b a Z ι) := ∀ g, diagonalIso b a hb ha g p = p

theorem sample_fixed (t : ι → Label Z) : fixedEvent b a hb ha (sampleVal b a t) := by
  intro g
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun w => propext (reads_invariant g w.1 w.2 t)

theorem fixed_lub [CompactSpace Z] [Nonempty Z] (p : Full b a Z ι) :
    fixedEvent b a hb ha p ↔
    IsLUB {q | q ≤ p ∧ ∃ t, sampleVal b a t = q} p := by
  obtain ⟨E,hE,rfl⟩ := event_rep _ p
  have same (t : ι → Label Z) {W} (mw : MeasurableSet W) :
      sampleVal b a t ≤ event _ W mw ↔ Below (residual (World Z)) (inputs b a ι)
        (sample rectangle labels t) W := by
    rw [sampleVal,event_le,eventually_curry_iff]
    simp only [Below,joint_sample,mem_ofPred_eq]
  have move : fixedEvent b a hb ha (event _ E hE) ↔
      ∀ g : Move, ∀ᶠ x in residual (World Z), ∀ᵐ y ∂inputs b a ι,
        (g • x,fun i => g • y i) ∈ E ↔ (x,y) ∈ E := by
    constructor
    · intro h g
      have e := congrArg Subtype.val (h g)
      change (↑(fun w => diag g w ∈ E) : Germ (orderFilter Z (inputs b a ι)) Prop) =
        ↑(fun w => w ∈ E) at e
      exact eventually_curry_iff.mp ((Germ.coe_eq.mp e).mono fun _ a => Iff.of_eq a)
    intro h g
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact (eventually_curry_iff.mpr (h g)).mono fun _ e => propext e
  rw [move,fixed_many b a hb ha hE]
  constructor
  · intro gen
    refine ⟨fun _ h => h.1,?_⟩
    intro q hq
    obtain ⟨W,mw,rfl⟩ := event_rep _ q
    exact eventually_curry_iff.mpr (gen W mw fun t ht =>
      (same t mw).mp (hq ⟨(same t hE).mpr ht,t,rfl⟩))
  intro lub W mw bound
  refine eventually_curry_iff.mp (show event _ E hE ≤ event _ W mw from lub.2 ?_)
  rintro _ ⟨h,t,rfl⟩
  exact (same t mw).mpr (bound t ((same t hE).mp h))


def compatibleRows (t u : ι → Label Z) : Prop :=
  ∀ i, ((t i).val ∩ (u i).val).Nonempty

include hb ha in
theorem sample_compatible [CompactSpace Z] [Nonempty Z] (t u : ι → Label Z) :
    sampleVal b a t ⊓ sampleVal b a u ≠ ⊥ ↔ compatibleRows t u := by
  constructor
  · intro h
    by_contra no
    apply h
    apply le_bot_iff.mp
    change event _ _ ((measurable_reads t).inter (measurable_reads u)) ≤ event _ _ MeasurableSet.empty
    rw [event_le]
    apply Eventually.of_forall
    rintro ⟨x,y⟩ ⟨ht,hu⟩
    apply no
    intro i
    obtain ⟨c,hc,mc⟩ := ht i
    obtain ⟨d,hd,md⟩ := hu i
    exact ⟨x.val (y i),mc _ hc,md _ hd⟩
  intro ok h
  let v : ι → Label Z := fun i => ⟨_,(t i).property.inter (u i).property⟩
  have bad : event (orderFilter Z (inputs b a ι)) _ ((measurable_reads t).inter (measurable_reads u))
      ≤ event _ _ MeasurableSet.empty := le_of_eq h
  apply prescribed_positive b a hb ha (fun _ => 0) v ok
  filter_upwards [eventually_curry_iff.mp ((event_le _).mp bad)] with x hx
  apply not_not.mpr
  apply compl_mem_ae_iff.mp
  filter_upwards [hx] with y hy
  intro hit
  apply hy
  constructor
  · intro i
    obtain ⟨c,hc,mc⟩ := hit.2 i
    exact ⟨c,hc,fun z hz => (mc z hz).1⟩
  intro i
  obtain ⟨c,hc,mc⟩ := hit.2 i
  exact ⟨c,hc,fun z hz => (mc z hz).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
