import Formalizations.UniversalNull.CoupledTests
import Formalizations.UniversalNull.FubiniEvents
import Formalizations.UniversalNull.RandomFunctor

/-! Collapse two full random steps over a complete Boolean algebra.
The first step can have new names for the entire second section. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace

variable {Γ Ω : Type} [MeasurableSpace Γ] [MeasurableSpace Ω]
    [CountablyGenerated Γ] [CountablyGenerated Ω] (γ : Measure Γ) [IsProbabilityMeasure γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Type u) [CompleteBooleanAlgebra M]

def pairBase : events (residual (Point (Extension γ M))) ≃o Rand γ M :=
  (stoneTruth _).symm.trans (present γ M)

def flattenRand : Rand μ (Extension γ M) ≃o Rand (γ.prod μ) M :=
  (Coupled.step (pairBase γ M) μ).trans (associate (residual (Point M)) γ μ).symm

def flatten : Extension μ (Extension γ M) ≃o Extension (γ.prod μ) M :=
  (present μ _).trans ((flattenRand γ μ M).trans (present (γ.prod μ) M).symm)

theorem flatten_eq (a) :
    associate (residual (Point M)) γ μ (present (γ.prod μ) M (flatten γ μ M a)) =
      Coupled.step (pairBase γ M) μ (present μ _ a) := by
  unfold flatten flattenRand
  simp

theorem first_matches (a : Extension γ M) {S} {m : MeasurableSet S}
    (ha : present γ M a = event _ S m) : Matches (pairBase γ M) (traceSet a) S :=
  ⟨(trace_open _).measurableSet,m,(congrArg (present γ M)
    ((stoneTruth (Extension γ M)).symm_apply_apply a)).trans ha⟩

theorem flatten_first (a : Extension γ M) {S} {m : MeasurableSet S}
    (ha : present γ M a = event _ S m) :
    present (γ.prod μ) M (flatten γ μ M (extend μ (Extension γ M) a)) =
      event _ ((fun z : Point M × Γ × Ω => (z.1,z.2.1)) ⁻¹' S)
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) m) := by
  apply (associate (residual (Point M)) γ μ).injective
  rw [flatten_eq]
  exact Coupled.step_base _ μ (first_matches γ M a ha)

theorem flatten_base (t : M) :
    flatten γ μ M (extend μ (Extension γ M) (extend γ M t)) = extend (γ.prod μ) M t := by
  apply (present (γ.prod μ) M).injective
  exact flatten_first γ μ M (extend γ M t) (base_eq γ t)

omit [CountablyGenerated Ω] in
theorem flatten_second {J : Set Ω} (m : MeasurableSet J) :
    flattenRand γ μ M (test μ (Extension γ M) J) =
      test (γ.prod μ) M (Prod.snd ⁻¹' J) := by
  rw [test_eq _ _ m,test_eq _ _ (measurable_snd m)]
  apply (associate (residual (Point M)) γ μ).injective
  change associate _ _ _ ((associate _ _ _).symm _) = _
  rw [OrderIso.apply_symm_apply]
  exact Coupled.step_test _ μ m

theorem flatten_pair (a : Extension μ (Extension γ M)) :
    ∃ S, ∃ m : MeasurableSet S,
      Coupled.lhs (pairBase γ M) μ m = present μ _ a ∧
      Coupled.rhs (pairBase γ M) μ m =
        associate (residual (Point M)) γ μ (present (γ.prod μ) M (flatten γ μ M a)) := by
  rw [flatten_eq]
  exact Coupled.paired _ _

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
