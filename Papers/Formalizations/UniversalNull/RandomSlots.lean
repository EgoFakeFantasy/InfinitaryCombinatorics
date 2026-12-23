import Formalizations.UniversalNull.RandomLaw

/-! Continuous representatives for conditional probabilities inside one slot.
The input parameter is a measurable event of positive probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {X W : Type*} [MeasurableSpace X] [CompleteBooleanAlgebra W]
    {L : Filter X} {ρ : BoundedLatticeHom (events L) W} (U : Reading ρ)

def Reading.regular : (X → ℝ≥0∞) →+ (Point W → ℝ≥0∞) where
  toFun := U.value
  map_zero' := funext fun x => tendsto_nhds_unique (U.cv _ x) tendsto_const_nhds
  map_add' f g := funext fun x => tendsto_nhds_unique (U.cv _ x) ((U.cv f x).add (U.cv g x))

theorem Reading.congr {f g : X → ℝ≥0∞} (eq : f =ᶠ[L] g) : U.value f = U.value g :=
  funext fun x => tendsto_nhds_unique ((U.cv f x).congr' (eq.filter_mono (U.fine x))) (U.cv g x)

theorem Reading.const (r : ℝ≥0∞) : U.value (fun _ => r) = fun _ => r :=
  funext fun x => tendsto_nhds_unique (U.cv _ x) tendsto_const_nhds

theorem Reading.scale (f : X → ℝ≥0∞) {r : ℝ≥0∞} (nr : r ≠ ∞) :
    U.value (fun z => r * f z) = fun x => r * U.value f x :=
  funext fun x => tendsto_nhds_unique (U.cv _ x)
    (ENNReal.Tendsto.const_mul (U.cv f x) (Or.inr nr))

theorem Reading.represent {Y : Type*} [CompleteBooleanAlgebra Y] (V : Reading (truthInv Y))
    {g f : Point Y → ℝ≥0∞} (cg : Continuous g) (e : g =ᶠ[residual _] f) :
    V.value f = g :=
  equal_continuous (V.continuous _) cg
    ((V.realize ⟨g,cg.measurable,e.symm⟩).trans e.symm)

theorem Reading.indicator (s : Set X) (m : MeasurableSet s) (r : ℝ≥0∞) :
    U.value (s.indicator (fun _ => r)) =
      (traceSet (ρ (event _ s m))).indicator (fun _ => r) := by
  funext y
  by_cases hy : y (ρ (event _ s m))
  · rw [indicator_of_mem (show y ∈ traceSet (ρ (event _ s m)) from hy)]
    apply tendsto_nhds_unique (U.cv _ y)
    apply tendsto_const_nhds.congr'
    filter_upwards [(U.test _ _ m).mpr hy] with z hz
    exact (indicator_of_mem hz (fun _ => r)).symm
  rw [indicator_of_notMem (show y ∉ traceSet (ρ (event _ s m)) from hy)]
  apply tendsto_nhds_unique (U.cv _ y)
  apply tendsto_const_nhds.congr'
  have miss : sᶜ ∈ U.filters y := Ultrafilter.compl_mem_iff_notMem.mpr
    (fun h => hy ((U.test _ _ m).mp h))
  filter_upwards [miss] with z hz
  exact (indicator_of_notMem (show z ∉ s from hz) (fun _ => r)).symm

namespace RandomColumn
open MeasureTheory

variable {Y M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra M]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Q : Law μ Y)

def Law.slot (D : Set Ω) (y : Point Y) (v : Rand μ Y) :=
  (μ D)⁻¹ * Q.p y (test μ Y D ⊓ v)

theorem Law.slot_charge {D : Set Ω} (m : MeasurableSet D) (p : μ D ≠ 0)
    (y : Point Y) : Charge (Q.slot D y) := by
  simp only [Charge,slot]
  have c := Q.strict.charge y
  refine ⟨by rw [inf_bot_eq,c.1,mul_zero],by
    rw [inf_top_eq,Q.test_mass m,ENNReal.inv_mul_cancel p (measure_ne_top _ _)],?_⟩
  intro a b h
  rw [inf_sup_left,c.2.2 _ _ (by rw [inf_inf_inf_comm,h,inf_bot_eq]),mul_add]

omit [IsProbabilityMeasure μ] in
theorem Law.slot_rep (V : Reading (truthInv Y)) {E : Set (Point Y × Ω)}
    (m : MeasurableSet E) {D : Set Ω} (d : MeasurableSet D) (p : μ D ≠ 0) :
    V.value (fun y => μ (D ∩ fibre E y) / μ D) =
      fun y => Q.slot D y (event _ E m) := by
  have eq : V.value (fun y => μ (D ∩ fibre E y)) =
      fun y => Q.p y (test μ Y D ⊓ event _ E m) := by
    apply V.represent (Q.cont _)
    rw [test_eq _ _ d]
    exact Q.mass _ ((measurable_snd d).inter m)
  simp_rw [div_eq_mul_inv, mul_comm _ (μ D)⁻¹]
  rw [V.scale _ (ENNReal.inv_ne_top.mpr p),eq]
  rfl

variable {p : Point M → Y → ℝ≥0∞} (I : NameIntegral p)

def slotName (D : Set Ω) (x : Point M) (v : Rand μ Y) :=
  I.op x (fun y => Q.slot D y v)

theorem slot_strict {D : Set Ω} (m : MeasurableSet D) (pos : μ D ≠ 0) :
    ∃ r, StrictName r (slotName Q I D) := by
  choose r hr using fun v => trace_rep _
    (measurableSet_lt (measurable_const (a := (0 : ℝ≥0∞)))
      (I.cont (fun y => Q.slot D y v)).measurable)
  exact ⟨r,fun x => average_charge (I.op x) (I.unit x) _ (Q.slot_charge m pos),
    fun v => ⟨_,(I.cont _).measurable,EventuallyEq.rfl⟩,
    fun v => (hr v).mono fun _ h => h.symm⟩

end RandomColumn

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
