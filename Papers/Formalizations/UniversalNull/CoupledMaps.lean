import Formalizations.UniversalNull.CoupledTests
import Formalizations.UniversalNull.RandomEvents

/-! Naturality of product transfer under maps respecting both
presentations. Measurability is proved on the paired sigma algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter SamplerState
open scoped ENNReal
universe u v

variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {L : Filter X} {K : Filter Y} [CountableInterFilter L] [CountableInterFilter K]
    (e : events L ≃o events K)

namespace Coupled
variable {X' Y' Ω : Type*} [MeasurableSpace X'] [MeasurableSpace Y'] [MeasurableSpace Ω]
    {L' : Filter X'} {K' : Filter Y'} [CountableInterFilter L'] [CountableInterFilter K']
    (e' : events L' ≃o events K') (f : X' → X) (g : Y' → Y)
    (lift : ∀ S T, Matches e S T → Matches e' (f ⁻¹' S) (g ⁻¹' T))

def pairMap : Coupled e' → Coupled e
  | left x => left (f x)
  | right y => right (g y)

include lift in
theorem pair_meas : Measurable (pairMap e e' f g) :=
  fun _ h => lift _ _ h

open RandomColumn
variable (μ : Measure Ω) [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω']
    (ν : Measure Ω') [IsProbabilityMeasure ν] (k : Ω' → Ω)

include lift in
theorem step_natural (mf : Measurable f) (mg : Measurable g) (mk : Measurable k)
    (lf : Tendsto (Prod.map f k) (L'.curry (ae ν)) (L.curry (ae μ)))
    (rg : Tendsto (Prod.map g k) (K'.curry (ae ν)) (K.curry (ae μ)))
    (b : events (L.curry (ae μ))) :
    step e' ν (pull _ (mf.prodMap mk) lf b) =
      pull _ (mg.prodMap mk) rg (step e μ b) := by
  obtain ⟨S,m,h,h'⟩ := paired e μ (b := b)
  rw [← h',← h]
  exact step_read e' ν (((pair_meas e e' f g lift).prodMap mk) m)

end Coupled

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
