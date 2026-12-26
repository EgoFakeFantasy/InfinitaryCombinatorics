import Formalizations.UniversalNull.StateRules
import Formalizations.UniversalNull.RandomSlots
import Formalizations.UniversalNull.CoupledValues

/-! Conditional masses in an arbitrary presentation by measurable events.
The representing functions are recovered continuously on the Stone space. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {X A : Type*} [MeasurableSpace X] [CompleteBooleanAlgebra A] {L : Filter X}
    {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    (e : A ≃o events L) (μ : Measure Ω) [IsProbabilityMeasure μ]

def readBack : BoundedLatticeHom (events L) A := .ofClass e.symm

theorem value_of_mem {ρ : BoundedLatticeHom (events L) A} (U : Reading ρ)
    {x : Point A} {S : Set X} (mS : MeasurableSet S) (hx : x (ρ (event L S mS)))
    {f : X → ℝ≥0∞} {r : ℝ≥0∞} (eq : ∀ y ∈ S, f y = r) : U.value f x = r := by
  apply tendsto_nhds_unique (U.cv f x)
  apply tendsto_const_nhds.congr'
  filter_upwards [(U.test _ _ mS).mpr hx] with z hz
  exact (eq _ hz).symm

variable [CountableInterFilter L]

def onSpace : Extension μ A ≃o events (L.curry (ae μ)) :=
  (present μ A).trans (Coupled.step (evIso e) μ)

omit [CountableInterFilter L] in
theorem matches_trace (a : A) {S : Set X} (m : MeasurableSet S) (ha : e a = event L S m) :
    Matches (evIso e) (traceSet a) S := by
  refine ⟨(trace_open a).measurableSet,m,?_⟩
  change e ((stoneTruth A).symm (stoneTruth A a)) = _
  rw [OrderIso.symm_apply_apply,ha]

theorem onSpace_base (a : A) {S : Set X} (m : MeasurableSet S) (ha : e a = event L S m) :
    onSpace e μ (extend μ A a) = event _ (Prod.fst ⁻¹' S) (measurable_fst m) :=
  Coupled.step_base (evIso e) μ (matches_trace e a m ha)

theorem onSpace_test {J : Set Ω} (mJ : MeasurableSet J) :
    onSpace e μ ((present μ A).symm (test μ A J)) =
      event _ (Prod.snd ⁻¹' J) (measurable_snd mJ) := by
  rw [test_eq _ _ mJ]
  exact Coupled.step_test (evIso e) μ mJ

theorem onSpace_mass (U : Reading (readBack e)) (v : Extension μ A)
    {E : Set (X × Ω)} (m : MeasurableSet E) (rep : onSpace e μ v = event _ E m)
    {J : Set Ω} (mJ : MeasurableSet J) :
    massAt μ J v = U.value (fun x => μ (J ∩ fibre E x)) := by
  obtain ⟨S,ms,rfl⟩ := Coupled.right_lift (evIso e) E m
  have eq : present μ A v = Coupled.lhs (evIso e) μ ms :=
    (Coupled.step (evIso e) μ).injective (rep.trans (Coupled.step_read _ μ ms).symm)
  obtain ⟨V⟩ := reading_exists (truthInv A)
  have left : V.value (fun x => μ (J ∩ fibre (Coupled.l (evIso e) ⁻¹' S) x)) =
      massAt μ J v := by
    apply V.represent (integrate_cont μ A J _)
    rw [integrate_trace,eq,test_eq _ _ mJ]
    exact (distribution μ A).mass _ ((measurable_snd mJ).inter (Coupled.ml _ ms))
  exact left.symm.trans (U.transport e (fun a => e.symm_apply_apply a) V
    (fun _ md => Coupled.mass _ μ ms mJ md))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
