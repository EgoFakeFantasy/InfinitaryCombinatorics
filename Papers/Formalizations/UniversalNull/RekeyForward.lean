import Formalizations.UniversalNull.ForwardPossible
import Formalizations.UniversalNull.InputMotion

/-! Instantiate the retained-region test with the maps of the original
forest installation. No new choice of maps at the diagonal step. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

variable {Z : Type*} [TopologicalSpace Z] {ν : Measure Input} {D : Table}

theorem installed_ns (s : Birth.Installed Z ν D.c) :
    QuasiMeasurePreserving (rekey s.d) ν ν := by
  apply nonsingular_of_ae (rekey_measurable s.d)
  apply tendsto_def.mpr
  intro S h
  let T := toMeasurable ν Sᶜ
  have m : MeasurableSet T := measurableSet_toMeasurable _ _
  have n : ν T = 0 := (measure_toMeasurable _).trans (mem_ae_iff.mp h)
  have off := (s.null T m).mpr (measure_mono_null inter_subset_right n)
  apply mem_of_superset (compl_mem_ae_iff.mpr off)
  intro w hw
  exact by_contra fun no => hw (subset_toMeasurable _ _ no)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {M W : Table → Type u} [∀ D, CompleteBooleanAlgebra (M D)]
    [∀ D, CompleteBooleanAlgebra (W D)] {A : Type u} [CompleteBooleanAlgebra A]
    {p : ∀ D, Point (M D) → A → ℝ≥0∞} {r : ∀ D, A → M D}

include hb ha in
theorem installed_step (S : ∀ D : Table, Birth.Installed Z (law b a) D.c)
    (P : ∀ D, Law (law b a) (M D)) (Q : Law (law b a) A)
    (e : ∀ D, W D ≃o Rand (law b a) (M D))
    (h : ∀ D, StrictName (r D) (p D))
    (old : ForwardPossible (law b a) (fun D q => r D q ≠ ⊥)) :
    ∃ (I : ∀ D, NameIntegral (p D)) (U : ∀ D, Reading (down (e D))),
      (∀ D, StrictName (nextSupport (rekey_measurable (S D).d) (installed_ns (D := D) (S D))
        (e D) (I D) Q) (nextName (rekey_measurable (S D).d) (installed_ns (D := D) (S D))
          (e D) (I D) Q (U D))) ∧
      (∀ D v, ∀ᶠ x in residual (Point (W D)),
        nextName (rekey_measurable (S D).d) (installed_ns (D := D) (S D)) (e D) (I D) Q (U D) x
          (base (law b a) A v) = p D (stonePull (prefixMap (e D)) x) v) ∧
      ForwardPossible (law b a) (fun D v =>
        nextSupport (rekey_measurable (S D).d) (installed_ns (D := D) (S D)) (e D) (I D) Q v ≠ ⊥) := by
  let I := fun D => Classical.choice (h D).integral
  let U := fun D => Classical.choice (reading_exists (down (e D)))
  have hz (D : Table) := rekey_state (rekey_measurable (S D).d) (installed_ns (D := D) (S D))
    (e D) (I D) Q (U D) (P D) (h D)
  exact ⟨I,U,fun D => (hz D).1,fun D => (hz D).2.2,
    rekey_family b a hb ha Q e I h old (fun D => rekey_measurable (S D).d) (fun D => installed_ns (D := D) (S D))
      (fun D T m => ((S D).null T m).mp)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
