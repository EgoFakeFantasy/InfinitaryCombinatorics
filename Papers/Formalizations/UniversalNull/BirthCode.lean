import Formalizations.UniversalNull.StoneCodes
import Formalizations.UniversalNull.TrackSample

/-! The probability is fixed at birth. Every subsequent specified map
uses this same code and every inserted endpoint reads the same bits. -/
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

open Relative

def Tracks (S : SamplerFrame b a hb ha Y A U) (t : ℕ → U Unit) (P : CantorCode Y) :=
  ∀ n, zeroEvent b a Y ⊓ S.sample Unit (t n) = zeroEvent b a Y ⊓ P.run b a n

theorem Tracks.up {t : ℕ → U Unit} {P : CantorCode Y} (h : Tracks S t P)
    (k : FrameArrow S S') :
    Tracks S' (k.u Unit ∘ t) (P.up k.y) := by
  intro n
  have e := congrArg (rebase (inputs b a Unit) k.y) (h n)
  rwa [InfHomClass.map_inf,InfHomClass.map_inf,zeroEvent,rebase_test _ zeroKeys_meas,
    k.sampling,CantorCode.run_up] at e

theorem Tracks.insert {t : ℕ → U Unit} {P : CantorCode Y} (h : Tracks S t P) (n : ℕ) :
    (i.cols S').left (zeroEvent b a H) ⊓ i.inserted S' (k.pos Unit (S.pinned Unit (t n))) =
      (i.cols S').left (zeroEvent b a H ⊓ (P.up (i.map.comp k.y)).run b a n) := by
  rw [← CantorCode.run_up]
  exact Endpoint.track_zero k i _ _ (h n)

variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T) (hi : Function.Injective f)

theorem grove_tracks (x : ℕ → T) (c : Columns f f) (diff : equalReal x c.left c.right = ⊥) :
    ∃ P : CantorCode (GroveBA f),
      Tracks (groveFrame f hi b a hb ha) (tupleSingle f ∘ x) P := by
  obtain ⟨F,mF,h,ok⟩ := grove_sample_name f x hi b a hb ha
  obtain ⟨P,r⟩ := stone_code b a f F mF ((ok c diff).mono fun _ k => k.1)
  refine ⟨P,fun n => ?_⟩
  rw [← r]
  exact zero_eq f b a F mF n _ (h n)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
