import Formalizations.UniversalNull.MassOperators
import Formalizations.UniversalNull.RandomStateLift

/-! Integrating a bounded name after adjoining a full random input.
One formula covers all presentations of the completed algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MassOp

variable {M W : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (e : W ≃o Rand μ M) (Q : Law μ M)

omit [IsProbabilityMeasure μ] in
theorem Law.on_presentation :
    StrictName (fun b => Q.proj (e b)) (fun x b => Q.p x (e b)) :=
  ⟨fun x => (Q.strict.charge x).pull (show BoundedLatticeHom W (Rand _ _) from e),
    fun b => Q.strict.read _,fun b => Q.strict.support _⟩

def Law.average : NameIntegral (fun x b => Q.p x (e b)) :=
  Classical.choice (Q.on_presentation e).integral

def restrictOp (J : Set Ω) : MassOp (Point W) (Point M) :=
  (Q.average e).massOp.comp (mask (traceSet (down e (test μ M J)))
    (trace_open _).measurableSet)

theorem restrict_cont (J : Set Ω) (f : Point W → ℝ≥0∞) :
    Continuous ((restrictOp e Q J).run f) := (Q.average e).cont _

theorem restrict_trace (J : Set Ω) (v : W) :
    (restrictOp e Q J).run (bit (traceSet v)) =
      fun x => Q.p x (test μ M J ⊓ e v) := by
  let t := down e (test μ M J)
  have h : traceSet t ∩ traceSet v = traceSet (t ⊓ v) := by
    ext y
    change y t ∧ y v ↔ y (t ⊓ v)
    rw [InfHomClass.map_inf]
    rfl
  have eq : (mask (traceSet t) (trace_open _).measurableSet).run (bit (traceSet v)) =
      bit (traceSet (t ⊓ v)) := (masked_bit _ _ _).trans (congrArg bit h)
  apply equal_continuous (restrict_cont _ _ _ _) (Q.cont _)
  change (fun x => (Q.average e).op x
    ((mask (traceSet t) (trace_open _).measurableSet).run (bit (traceSet v)))) =ᶠ[_] _
  rw [eq]
  have z : e (t ⊓ v) = test μ M J ⊓ e v := by
    rw [e.map_inf]
    exact congrArg (· ⊓ e v) (e.apply_symm_apply _)
  exact ((Q.average e).read (t ⊓ v)).mono fun x hx =>
    hx.trans (congrArg (Q.p x) z)

theorem restrict_reading (U : Reading (down e)) (V : Reading (truthInv M))
    {J : Set Ω} (mJ : MeasurableSet J) {F : Point M × Ω → ℝ≥0∞}
    (m : Measurable F) {r : ℝ≥0∞} (nr : r ≠ ∞) (bd : ∀ t, F t ≤ r) :
    (restrictOp e Q J).run (U.value F) =
      V.value (fun x => ∫⁻ w in J, F (x,w) ∂μ) := by
  apply ((restrictOp e Q J).comp U.massOp).bounded
    (V.massOp.comp (sectionOp _ μ J)) _ m nr bd
  intro E me
  change (restrictOp e Q J).run (U.value (E.indicator (fun _ => 1))) =
    V.value ((sectionOp _ μ J).run (bit E))
  rw [U.indicator E me,section_bit _ _ me]
  have h := restrict_trace e Q J (down e (event (order μ M) E me))
  unfold bit at h
  rw [h,show e (down e (event (order μ M) E me)) = event _ E me from e.apply_symm_apply _]
  symm
  apply V.represent (Q.cont _)
  rw [test_eq _ _ mJ]
  exact Q.mass _ ((measurable_snd mJ).inter me)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
