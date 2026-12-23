import Formalizations.UniversalNull.RandomEvents
import Formalizations.UniversalNull.BaseEvaluation

/-! Conditional section probability on the full random algebra.
The adjunction concerns every joint event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Law (μ : Measure Ω) (M : Type*) [CompleteBooleanAlgebra M] where
  p : Point M → Rand μ M → ℝ≥0∞
  proj : Rand μ M → M
  strict : StrictName proj p
  cont : ∀ b, Continuous (fun y => p y b)
  mass : ∀ E (m : MeasurableSet E), ∀ᶠ y in residual (Point M),
    p y (event _ E m) = μ (fibre E y)

theorem law_exists (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Type*) [CompleteBooleanAlgebra M] :
    Nonempty (Law μ M) := by
  obtain ⟨U⟩ := reading_exists (truthInv M)
  choose p hp cv using fun x => section_at (U.filters x) (U.fine x) μ
    (Measure.AbsolutelyContinuous.rfl : μ ≪ μ)
  have eq (E : Set (Point M × Ω)) (m : MeasurableSet E) :
      (fun y => p y (event _ E m)) = U.value (fun y => μ (fibre E y)) :=
    funext fun x => tendsto_nhds_unique (cv x E m) (U.cv _ x)
  have cont (b : Rand μ M) : Continuous (fun y => p y b) := by
    obtain ⟨E,m,rfl⟩ := event_rep _ b
    rw [eq E m]
    exact U.continuous _
  choose r hr using fun b => trace_rep _ (measurableSet_lt (measurable_const (a := (0 : ℝ≥0∞)))
    (cont b).measurable)
  refine ⟨⟨p,r,⟨hp,fun b => ⟨_,(cont b).measurable,EventuallyEq.rfl⟩,
    fun b => (hr b).mono fun _ h => h.symm⟩,cont,fun E m => ?_⟩⟩
  change (fun y => p y (event _ E m)) =ᶠ[residual _] _
  rw [eq E m]
  exact U.realize ⟨_,measurable_measure_prodMk_left (ν := μ) m,EventuallyEq.rfl⟩

namespace Law
variable (P : Law μ M)

theorem adj : GaloisConnection P.proj (base μ M) := by
  intro b a
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  rw [← trace_residual_le,base_eq,event_le,eventually_curry_iff]
  apply eventually_congr
  filter_upwards [P.strict.support (event _ E m),P.mass E m] with x hx e
  rw [← hx,e]
  change (0 < μ (fibre E x) → x a) ↔ (∀ᵐ w ∂μ, w ∈ fibre E x → x a)
  by_cases ha : x a
  · exact iff_of_true (fun _ => ha) (Eventually.of_forall fun _ _ => ha)
  simp only [ha,imp_false,not_lt,nonpos_iff_eq_zero]
  exact compl_mem_ae_iff.symm

theorem test_mass {J : Set Ω} (m : MeasurableSet J) (x : Point M) :
    P.p x (test μ M J) = μ J := by
  rw [test_eq _ _ m]
  apply clopen_eq (P.cont _) (a := ⊤) _ x (by simp)
  exact (P.mass _ (measurable_snd m)).mono fun _ h _ => h

theorem old (a : M) {J : Set Ω} (m : MeasurableSet J) :
    (fun y => P.p y (base μ M a ⊓ test μ M J)) =
      (fun y => μ J * (traceSet a).indicator (fun _ => 1) y) := by
  funext y
  rw [base_eq,test_eq _ _ m]
  have k := P.mass _ ((measurable_fst (trace_open a).measurableSet).inter (measurable_snd m))
  by_cases e : y a
  · rw [indicator_of_mem (show y ∈ traceSet a from e),mul_one]
    apply clopen_eq (P.cont _) _ y e
    filter_upwards [k] with x h hx
    exact h.trans (congrArg μ (Set.ext fun w => and_iff_right hx))
  rw [indicator_of_notMem (show y ∉ traceSet a from e),mul_zero]
  apply clopen_eq (P.cont _) (a := aᶜ) _ y (by rw [map_compl']; exact e)
  filter_upwards [k] with x h
  rw [map_compl']
  intro hx
  exact h.trans ((congrArg μ (Set.ext fun w => iff_of_false
    (fun (hw : x a ∧ w ∈ J) => hx hw.1) id)).trans measure_empty)

theorem natural (Q : Law μ A) (i : CompleteLatticeHom M A) (b : Rand μ M) :
    (fun y => Q.p y (lift μ i b)) =
      fun y => P.p (stonePull i.toBoundedLatticeHom y) b := by
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  apply equal_continuous (Q.cont _) ((P.cont _).comp (continuous_pull _))
  filter_upwards [Q.mass _ (change_meas i m),
    (residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually (P.mass E m)]
    with y l r
  exact l.trans r.symm

end Law

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
