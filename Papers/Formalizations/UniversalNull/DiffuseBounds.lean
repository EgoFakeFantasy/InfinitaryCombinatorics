import Formalizations.UniversalNull.StoneCodes
import Formalizations.UniversalNull.WindowBound

/-! A name for the comparisons with the dyadic budgets. Nullity
only needs these countably many comparisons, even for a new law.
All sets of reals tested against this name may be arbitrary. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

def WindowBound.Reads (b : WindowBound M) (x : Point M) (μ : Measure Bits) :=
  ∀ j W, x (b.allow j W) ↔ μ (W : Set Bits) ≤ budget j

def WindowBound.Diffuse (b : WindowBound M) :=
  ∀ᶠ x in residual (Point M), ∃ μ : Measure Bits,
    IsProbabilityMeasure μ ∧ NoAtoms μ ∧ b.Reads x μ

open Classical in
def WindowBound.constant (M : Type u) [CompleteBooleanAlgebra M] (μ : Measure Bits) :
    WindowBound M :=
  ⟨fun j W => if μ (W : Set Bits) ≤ budget j then ⊤ else ⊥⟩

theorem WindowBound.constant_reads (μ : Measure Bits) (x : Point M) :
    (WindowBound.constant M μ).Reads x μ := by
  intro j W
  simp only [constant]
  split <;> simp_all

theorem WindowBound.constant_diffuse (M : Type u) [CompleteBooleanAlgebra M]
    (μ : Measure Bits) [IsProbabilityMeasure μ] [NoAtoms μ] :
    (WindowBound.constant M μ).Diffuse :=
  Eventually.of_forall fun x => ⟨μ,inferInstance,inferInstance,constant_reads μ x⟩

theorem WindowBound.realize (f : Point M → Measure Bits)
    (m : ∀ j W, MeasurableSet {x | f x (W : Window) ≤ budget j}) :
    ∃ b : WindowBound M, ∀ᶠ x in residual (Point M), b.Reads x (f x) := by
  letI := countable_windows
  choose l k using fun j W => trace_rep _ (m j W)
  exact ⟨⟨l⟩,eventually_countable_forall.mpr fun j =>
    eventually_countable_forall.mpr (k j)⟩

theorem CantorCode.meas_mass (P : CantorCode M) (μ : Measure Bits) [IsFiniteMeasure μ]
    (W : Window) : Measurable (fun w => (μ.map (P.val w)) (W : Set Bits)) := by
  have h : Measurable (fun y : Point M × Bits => P.val y.1 y.2) :=
    (continuous_eval (F := C(Bits,Bits))).measurable.comp
      ((P.meas.comp measurable_fst).prodMk measurable_snd)
  have e : MeasurableSet (W : Set Bits) := W.isClopen.isOpen.measurableSet
  simp only [Measure.map_apply (Continuous.measurable (ContinuousMap.continuous _)) e]
  exact measurable_measure_prodMk_left (ν := μ) (h e)

theorem CantorCode.comparisons (P : CantorCode M) (μ : Measure Bits)
    [IsProbabilityMeasure μ]
    (d : ∀ᶠ x in residual (Point M), NoAtoms (μ.map (P.val x))) :
    ∃ b : WindowBound M, b.Diffuse ∧
      ∀ᶠ x in residual (Point M), b.Reads x (μ.map (P.val x)) := by
  obtain ⟨b,h⟩ := WindowBound.realize (fun x => μ.map (P.val x))
    (fun j W => measurableSet_le (P.meas_mass μ W) measurable_const)
  refine ⟨b,?_,h⟩
  filter_upwards [h,d] with x k t
  refine ⟨_,⟨?_⟩,t,k⟩
  rw [Measure.map_apply (P.val x).continuous.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
