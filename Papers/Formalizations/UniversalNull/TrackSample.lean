import Formalizations.UniversalNull.ZeroReading
import Formalizations.UniversalNull.InsertionPath

/-! Transport one key-zero equality across an arbitrary sampler arrow
and an arbitrary upper endpoint. The old condition can depend on all
the forcing between the original forest and the new endpoint. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable {S : SamplerFrame b a hb ha Y A U}
variable {Y' : Type u} [CompleteBooleanAlgebra Y']
    {A' U' : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A' F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U' F)]
    {S' : SamplerFrame b a hb ha Y' A' U'}

variable {H : Type u} [CompleteBooleanAlgebra H]
    (k : FrameArrow S S') (i : Endpoint Y' H)

theorem Endpoint.track (x : U Unit) :
    (i.cols S').left (rebase (inputs b a Unit) (i.map.comp k.y) (S.sample Unit x)) =
      i.inserted S' (k.pos Unit (S.pinned Unit x)) := by
  rw [← rebase_comp,k.sampling,k.pin,i.identified]

theorem Endpoint.track_zero (x : U Unit) (v : Extension (inputs b a Unit) Y)
    (h : zeroEvent b a _ ⊓ S.sample Unit x = zeroEvent b a _ ⊓ v) :
    (i.cols S').left (zeroEvent b a H) ⊓ i.inserted S' (k.pos Unit (S.pinned Unit x)) =
      (i.cols S').left (zeroEvent b a H ⊓ rebase (inputs b a Unit) (i.map.comp k.y) v) := by
  rw [← Endpoint.track k i,← InfHomClass.map_inf]
  apply congrArg (i.cols S').left
  have e := congrArg (rebase (inputs b a Unit) (i.map.comp k.y)) h
  rwa [InfHomClass.map_inf,InfHomClass.map_inf,zeroEvent,rebase_test _ zeroKeys_meas] at e

theorem Endpoint.test_zero (S' : SamplerFrame b a hb ha Y' A' U')
    (q : H) (n : q ≠ ⊥) :
    i.old S' q ⊓ (i.cols S').left (zeroEvent b a H) ≠ ⊥ := by
  change (i.cols S').left (extend (inputs b a Unit) H q) ⊓ _ ≠ ⊥
  rw [← InfHomClass.map_inf,← BotHomClass.map_bot (i.cols S').left,ne_eq,(i.cols S').injL.eq_iff]
  exact zero_meets b a H (ha 0) q n

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
