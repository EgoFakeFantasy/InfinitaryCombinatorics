import InfinitaryCombinatorics.PCF.SpectralRelayAssembly

/-!
# All ranks, without a finite-frontier hypothesis

The first table handles all the singleton traces. The second
combines arbitrarily many exceptional groups. The ordinary ranks
are carried separately until the final finite union.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- Simultaneous assembly from a relative atom bound and light relays. -/
theorem spectral_of_first_relays
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (width : ∀ μ, WideTrace a μ → #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ)
    (rows : ∀ μ, WideTrace a μ →
      LabelRelay a {ν | FirstAtom a μ ν} {ν | FirstTrace a μ ν}) :
    SpectralComplete a := by
  rcases finite_or_infinite I with hf|hinf
  · exact spectral_complete_finite hr hp
  have hi := aleph0_le_mk I
  have src : ∀ ν ∈ wideAtoms a, Possible a ν := by
    rintro _ ⟨_,_,atom⟩
    exact atom.trace.possible hr
  have dst : ∀ ν ∈ wideRanks a, Possible a ν := by
    rintro _ ⟨_,_,birth⟩
    exact birth.possible hr
  have ordinary := ordinary_book hr hp
  have old := ordinary.reserve hr hp hi (by
    rintro ν (⟨i,rfl⟩|⟨μ,_,_,birth⟩)
    · exact possible_coordinate a hr i
    exact birth.possible hr)
  have small := (wideAtoms.light hr hp width).reserve hr hp hi src
  have big := (relay_of_first_relays rows).reserve hr hp hi small src dst
  have part : SpectralReserve a {ν | Possible a ν} := by
    apply (old.union big hr hp).mono
    intro ν p
    by_cases h : ν ∈ range a
    · exact Or.inl (Or.inl h)
    obtain ⟨μ,lim,birth⟩ := Possible.first_trace p hr hp h
    by_cases w : WideTrace a μ
    · exact Or.inr ⟨μ,w,birth⟩
    exact Or.inl (Or.inr ⟨μ,lim,w,birth⟩)
  exact ⟨part.1,part.system hr hp⟩

end InfinitaryCombinatorics.PCF
