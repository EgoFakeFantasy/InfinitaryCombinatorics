import Formalizations.UniversalNull.SectionCharge
import Formalizations.UniversalNull.StateComposition

/-! The full random step over a complete Boolean algebra, presented
by joint Borel sets modulo residual-then-almost-everywhere equality. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {L : Filter S} {K : Filter T}

def pull (g : S → T) (m : Measurable g) (h : Tendsto g L K) :
    BoundedLatticeHom (events K) (events L) where
  toFun p := ⟨p.val.compTendsto g h,by
    obtain ⟨s,ms,rfl⟩ := event_rep K p
    exact ⟨g ⁻¹' s,m ms,rfl⟩⟩
  map_inf' p q := by
    obtain ⟨s,ms,rfl⟩ := event_rep K p
    obtain ⟨t,mt,rfl⟩ := event_rep K q
    rfl
  map_sup' p q := by
    obtain ⟨s,ms,rfl⟩ := event_rep K p
    obtain ⟨t,mt,rfl⟩ := event_rep K q
    rfl
  map_top' := rfl
  map_bot' := rfl

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

abbrev order (M : Type*) [CompleteBooleanAlgebra M] :=
  (residual (Point M)).curry (ae μ)

abbrev Rand (M : Type*) [CompleteBooleanAlgebra M] := events (order μ M)

def base (M : Type*) [CompleteBooleanAlgebra M] : BoundedLatticeHom M (Rand μ M) :=
  (pull Prod.fst measurable_fst (L := order μ M) (K := residual (Point M)) (by
    apply tendsto_def.mpr
    intro t ht
    apply eventually_curry_iff.mpr
    exact (show ∀ᶠ x in residual (Point M), x ∈ t from ht).mono
      fun _ hx => Eventually.of_forall fun _ => hx)).comp (.ofClass (stoneTruth M))

theorem base_eq (a : M) : base μ M a = event _ (Prod.fst ⁻¹' traceSet a)
    (measurable_fst (trace_open a).measurableSet) := rfl

open Classical in
def test (M : Type*) [CompleteBooleanAlgebra M] (J : Set Ω) : Rand μ M :=
  if m : MeasurableSet J then event _ (Prod.snd ⁻¹' J) (measurable_snd m) else ⊥

theorem test_eq (M : Type*) [CompleteBooleanAlgebra M] {J : Set Ω} (m : MeasurableSet J) :
    test μ M J = event _ (Prod.snd ⁻¹' J) (measurable_snd m) := by simp [test,m]

variable (i : CompleteLatticeHom M A)

def changeBase : Point A × Ω → Point M × Ω :=
  fun p => (stonePull i.toBoundedLatticeHom p.1,p.2)

theorem change_meas : Measurable (changeBase (Ω := Ω) i) :=
  ((continuous_pull _).measurable.comp measurable_fst).prodMk measurable_snd

theorem change_tendsto : Tendsto (changeBase i) (order μ A) (order μ M) := by
  apply tendsto_def.mpr
  intro E h
  apply eventually_curry_iff.mpr
  exact (residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually
    (eventually_curry_iff.mp h)

def lift : BoundedLatticeHom (Rand μ M) (Rand μ A) :=
  pull (changeBase i) (change_meas i) (change_tendsto μ i)

theorem lift_eq (E : Set (Point M × Ω)) (m : MeasurableSet E) :
    lift μ i (event _ E m) = event _ (changeBase i ⁻¹' E) (change_meas i m) := rfl

theorem lift_base (a : M) : lift μ i (base μ M a) = base μ A (i a) := rfl

theorem lift_test {J : Set Ω} (m : MeasurableSet J) :
    lift μ i (test μ M J) = test μ A J := by rw [test_eq μ M m,test_eq μ A m]; rfl


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
