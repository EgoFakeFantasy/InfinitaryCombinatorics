import Formalizations.UniversalNull.CoupledStep

/-! Cut and integral tests are carried through the same isomorphism
as the old events and the input tests. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter SamplerState
open scoped ENNReal
universe u v

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {L : Filter X} {K : Filter Y} [CountableInterFilter L] [CountableInterFilter K]
    (e : events L ≃o events K)

namespace Coupled
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem step_rect {S : Set X} {T : Set Y} (h : Matches e S T)
    {J : Set Ω} (mJ : MeasurableSet J) :
    step e μ (event _ (S ×ˢ J) (h.ml.prod mJ)) = event _ (T ×ˢ J) (h.mr.prod mJ) := by
  have m : MeasurableSet (glue (e := e) S T) := h
  exact step_read e μ (m.prod mJ)

theorem step_base {S : Set X} {T : Set Y} (h : Matches e S T) :
    step e μ (event _ (Prod.fst ⁻¹' S) (measurable_fst h.ml)) =
      event _ (Prod.fst ⁻¹' T) (measurable_fst h.mr) := by
  have m : MeasurableSet (glue (e := e) S T) := h
  exact step_read e μ (measurable_fst m)

theorem step_test {J : Set Ω} (mJ : MeasurableSet J) :
    step e μ (event _ (Prod.snd ⁻¹' J) (measurable_snd mJ)) =
      event _ (Prod.snd ⁻¹' J) (measurable_snd mJ) :=
  step_read e μ (measurable_snd mJ)

theorem paired {b : events (L.curry (ae μ))} :
    ∃ S, ∃ ms : MeasurableSet S, lhs e μ ms = b ∧ rhs e μ ms = step e μ b := by
  obtain ⟨E,m,rfl⟩ := event_rep _ b
  obtain ⟨S,ms,rfl⟩ := left_lift e E m
  exact ⟨_,ms,rfl,(step_read e μ ms).symm⟩

theorem mass {S : Set (Coupled e × Ω)} (ms : MeasurableSet S)
    {J : Set Ω} (mJ : MeasurableSet J) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    Matches e {x | μ (J ∩ fibre (l e ⁻¹' S) x) ∈ D}
      {y | μ (J ∩ fibre (r e ⁻¹' S) y) ∈ D} := by
  have h : MeasurableSet {p | μ (J ∩ fibre S p) ∈ D} :=
    (measurable_measure_prodMk_left (ν := μ) ((measurable_snd mJ).inter ms)) mD
  exact h

theorem integral {F : Coupled e × Ω → ℝ≥0∞} (mF : Measurable F)
    {J : Set Ω} (_mJ : MeasurableSet J) {D : Set ℝ≥0∞} (mD : MeasurableSet D) :
    Matches e {x | (∫⁻ w in J, F (left x,w) ∂μ) ∈ D}
      {y | (∫⁻ w in J, F (right y,w) ∂μ) ∈ D} := by
  have h : MeasurableSet {p | (∫⁻ w in J, F (p,w) ∂μ) ∈ D} :=
    (mF.lintegral_prod_right' (ν := μ.restrict J)) mD
  exact h

end Coupled

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
