import Formalizations.UniversalNull.RandomSlots
import Formalizations.UniversalNull.ForwardPossible

/-! A single table works for a joint Borel event. Conditional masses
are integrated with one common state before choosing a slot. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Law μ Y)

variable {p : Point M → Y → ℝ≥0∞} (I : NameIntegral p)
    {r : Y → M} (h : StrictName r p)

include h in
theorem hit_slot {ι : Type*} [Fintype ι] (D : ι → Set Ω)
    (md : ∀ i, MeasurableSet (D i)) (pd : ∀ i, μ (D i) ≠ 0)
    {E : Set (Point Y × Ω)} (m : MeasurableSet E)
    {L : Set Ω} {δ : ℝ≥0∞} (gap : μ (L \ ⋃ i, D i) < δ)
    {d : Y} (nd : r d ≠ ⊥)
    (lb : ∀ᶠ y in residual (Point Y), y d → δ ≤ μ (fibre E y ∩ L))
    {s : ι → Rand μ Y → M} (hs : ∀ i, StrictName (s i) (slotName Q I (D i))) :
    ∃ i, s i (event _ E m) ≠ ⊥ := by
  obtain ⟨V⟩ := reading_exists (truthInv Y)
  let v := event (order μ Y) E m
  obtain ⟨x,hx,h1,h2,h3⟩ := (dense_of_mem_residual
    ((h.support d).and ((I.read d).and (eventually_countable_forall.mpr
      (fun i => (hs i).support v))))).inter_open_nonempty _
    (trace_open _) (point_of_pos nd)
  obtain ⟨ε,pe,le⟩ := exists_between (tsub_pos_of_lt gap)
  have fin : ε ≠ ∞ := ne_top_of_lt le
  let T := {y : Point Y | y d ∧ δ ≤ μ (fibre E y ∩ L)}
  let J := (I.op x).comp V.regular
  have hit : 0 < J (T.indicator (fun _ => ε)) := by
    have eq : V.value (T.indicator (fun _ => ε)) =
        fun y => ε * (traceSet d).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      have t : T.indicator (fun _ => ε) =ᶠ[residual _]
          (fun y => ε * (traceSet d).indicator (fun _ => (1 : ℝ≥0∞)) y) := by
        filter_upwards [lb] with y hy
        by_cases k : y d
        · rw [indicator_of_mem (show y ∈ T from ⟨k,hy k⟩),
            indicator_of_mem (show y ∈ traceSet d from k),mul_one]
        simp [indicator_of_notMem (show y ∉ T from fun a => k a.1),
          indicator_of_notMem (show y ∉ traceSet d from k)]
      rw [V.congr t,V.scale _ fin]
      rw [V.indicator _ (trace_open d).measurableSet,inv_trace]
    change 0 < I.op x (V.value _)
    rw [eq,I.hom x ε fin,h2]
    exact ENNReal.mul_pos pe.ne' (h1.mpr hx).ne'
  have high (y) (hy : y ∈ T) : μ (L \ ⋃ i, D i) + ε ≤ μ (L ∩ fibre E y) := by
    rw [inter_comm,add_comm]
    exact (add_le_add le.le le_rfl).trans ((tsub_add_cancel_of_le gap.le).le.trans hy.2)
  obtain ⟨i,hi⟩ := RandomState.forward_positive J μ (fibre E) L D pd T hit high
  change 0 < I.op x (V.value _) at hi
  rw [Q.slot_rep V m (md i) (pd i)] at hi
  refine ⟨i,fun z => ?_⟩
  have yes : x (s i (event _ E m)) := (h3 i).mp hi
  simp [z] at yes

instance : Countable Table := by
  let g (D : Table) : Σ n, Fin n → Cell := ⟨D.n,D.c⟩
  refine Function.Injective.countable (f := g) ?_
  rintro ⟨n,c,h,p⟩ ⟨k,d,l,q⟩ e
  change (⟨n,c⟩ : Σ n, Fin n → Cell) = ⟨k,d⟩ at e
  cases e
  rfl

instance : Nonempty (Σ D : Table, Fin D.n) :=
  ⟨⟨⟨1,fun _ => slot 0 (0,fun _ => false),Nat.one_pos,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,0⟩⟩

theorem region_hit {ν : Measure Input} (v : Rand ν Y) (ne : v ≠ ⊥) :
    ∃ L, Region L ∧ v ⊓ test ν Y L ≠ ⊥ := by
  let c (k : ℕ) := slot 0 (k,fun _ => false)
  have cover : univ ⊆ ⋃ k, cyl (c k) := by
    intro w _
    apply mem_iUnion.mpr
    refine ⟨w.1,?_⟩
    change code 0 w = code 0 (w.1,fun _ => false)
    exact Prod.ext rfl (Subsingleton.elim _ _)
  obtain ⟨k,hk⟩ := reserve v ne _ MeasurableSet.univ (fun k => cyl (c k))
    (fun _ => cyl_measurable _) cover
  rw [show univ \ cyl (c k) = (cyl (c k))ᶜ from Set.ext fun x => and_iff_right (mem_univ _),compl_compl] at hk
  refine ⟨_,⟨⟨(k,fun _ => false),rfl⟩,1,fun _ => c k,?_⟩,hk⟩
  exact (iUnion_const (ι := Fin 1) (cyl (c k))).symm

variable {W : Table → Type u} [∀ D, CompleteBooleanAlgebra (W D)]
    {ρ : ∀ D, Point (W D) → Y → ℝ≥0∞} {R : ∀ D, Y → W D}
    (J : ∀ D, NameIntegral (ρ D)) (g : ∀ D, StrictName (R D) (ρ D))
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb ha g in
theorem hit_table (P : Law (law b a) Y)
    (possible : ForwardPossible (law b a) (fun D d => R D d ≠ ⊥))
    (s : ∀ D : Table, Fin D.n → Rand (law b a) Y → W D)
    (hs : ∀ D i, StrictName (s D i) (slotName P (J D) (cyl (D.c i))))
    (v : Rand (law b a) Y) (nv : v ≠ ⊥) : ∃ D i, s D i v ≠ ⊥ := by
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  obtain ⟨L,reg,hit⟩ := region_hit _ nv
  obtain ⟨d,nd,δ,pos,lb⟩ := event_piece P m reg.meas hit
  obtain ⟨D,fit,nr⟩ := possible d nd L reg δ pos
  have pd (i) : law b a (cyl (D.c i)) ≠ 0 := fun h =>
    (mass_pos b a hb ha _).ne' ((measureReal_eq_zero_iff).mpr h)
  exact ⟨D,hit_slot P (J D) (g D) _ (fun i => cyl_measurable _) pd m fit.2.1 nr lb (hs D)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
