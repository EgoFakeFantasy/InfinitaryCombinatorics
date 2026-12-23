import Formalizations.UniversalNull.StateCoherence

/-! A Boolean-valued sampler is a probability name. Its integral on
bounded continuous names is evaluation after pullback, even when the
sampler is not a complete map. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

variable {A M : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    (θ : BoundedLatticeHom A M)

def booleanState (x : Point M) (a : A) := bit (traceSet (θ a)) x

theorem boolean_state_strict : StrictName θ (booleanState θ) := by
  classical
  constructor
  · intro x
    refine ⟨by simp [booleanState,bit,traceSet],by simp [booleanState,bit,traceSet],?_⟩
    intro a b d
    have no : ¬ (x (θ a) ∧ x (θ b)) := by
      have h := congrArg (fun c => x (θ c)) d
      simpa using h
    by_cases ha : x (θ a)
    · have hb : ¬ x (θ b) := fun h => no ⟨ha,h⟩
      simp [booleanState,bit,traceSet,ha,hb]
    by_cases hb : x (θ b) <;> simp [booleanState,bit,traceSet,ha,hb]
  · intro a
    exact ⟨_,bit_meas (trace_open (θ a)).measurableSet,EventuallyEq.rfl⟩
  intro a
  apply Eventually.of_forall
  intro x
  by_cases ha : x (θ a) <;> simp [booleanState,bit,traceSet,ha]

theorem boolean_state_eval (I : NameIntegral (booleanState θ))
    {f : Point A → ℝ≥0∞} (cf : Continuous f) {b : ℝ≥0∞} (nb : b ≠ ∞)
    (bd : ∀ x, f x ≤ b) : I.massOp.run f = (along θ).run f := by
  apply I.massOp.stone (along θ) _ cf nb bd
  intro a
  rw [along_bit]
  exact equal_continuous (I.cont _) (cut_cont (θ a) (continuous_const (y := (1 : ℝ≥0∞))))
    (I.read a)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
