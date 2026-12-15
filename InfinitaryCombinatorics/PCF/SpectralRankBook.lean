import InfinitaryCombinatorics.PCF.SpectralTransferBooks
import InfinitaryCombinatorics.PCF.SpectralLightTransfer

/-!
# Covering the spectrum by independently separated parts

The transfer obligation is delayed until separation of the whole
spectrum has been certified. The rank bounds themselves must never
assume this global separation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- None of the regular thresholds is approached from below. -/
def RankBound (Λ : Set Cardinal.{u}) : Prop :=
  ∀ θ : Cardinal.{u}, θ.IsRegular → ∃ ρ < θ, ∀ ν ∈ Λ, ν < θ → ν ≤ ρ

theorem RankBound.mono (cap : RankBound Λ) {D : Set Cardinal.{u}}
    (sub : D ⊆ Λ) : RankBound D := by
  intro θ h
  obtain ⟨ρ,lo,hi⟩ := cap θ h
  exact ⟨ρ,lo,fun ν p => hi _ (sub p)⟩

/-- Local rank bounds together with a deferred table construction. -/
def SpectralReserve (a : I → Cardinal.{u}) (Λ : Set Cardinal.{u}) : Prop :=
  RankBound Λ ∧ (RankBound {ν | Possible a ν} → TransferBook a Λ)

theorem SpectralReserve.mono (part : SpectralReserve a Λ) {D : Set Cardinal.{u}}
    (sub : D ⊆ Λ) : SpectralReserve a D :=
  ⟨part.1.mono sub,fun sep => (part.2 sep).mono sub⟩

theorem SpectralReserve.union (part : SpectralReserve a Λ) {D : Set Cardinal.{u}}
    (other : SpectralReserve a D)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : SpectralReserve a (Λ ∪ D) := by
  refine ⟨?_,fun sep => (part.2 sep).union (other.2 sep) hr hp⟩
  intro θ h
  obtain ⟨ρ,lo,cap⟩ := part.1 θ h
  obtain ⟨σ,lt,cap'⟩ := other.1 θ h
  refine ⟨max ρ σ,max_lt lo lt,?_⟩
  rintro ν (p|p) low
  · exact (cap _ p low).trans (le_max_left _ _)
  exact (cap' _ p low).trans (le_max_right _ _)

/-- Closing the table on the full spectrum discharges the latent
global rank requirement. -/
theorem SpectralReserve.system (part : SpectralReserve a {ν | Possible a ν})
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) : HasSpectralSystem a :=
  (part.2 part.1).system hr hp

end InfinitaryCombinatorics.PCF
