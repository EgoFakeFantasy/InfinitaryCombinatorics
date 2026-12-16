import InfinitaryCombinatorics.PCF.SpectralRemoteRoute

/-!
# Full nesting from remote levels

The only count concerns ranks first isolated at each individual
fixed accumulation point. The global rank separation condition is
kept explicit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- One full-spectrum family, allowing arbitrarily many singular
fixed points as well as unbounded finite routing depths. -/
theorem spectral_of_remote_levels
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (width : ∀ μ ∈ FixedFrontier a, #{ν // RemoteLevel a μ ν} ≤ lift.{u+1} μ) :
    HasSpectralSystem a := by
  classical
  rcases finite_or_infinite I with hf|hinf
  · exact (spectral_complete_finite hr hp).2
  have hi := aleph0_le_mk I
  let L := {ν | Possible a ν}
  obtain ⟨X,b,inj,eq⟩ := possible_list (Λ := L) hr hp (fun _ t => t)
  have ok (x) : Possible a (b x) := eq.subset (mem_range_self _)
  have all (ν) (p : Possible a ν) : ν ∈ range b := eq.symm.subset p
  have sp : SeparatedRanks b := by
    intro θ ht
    obtain ⟨ρ,lo,cap⟩ := sep θ ht
    exact ⟨ρ,lo,fun x => cap _ (ok x)⟩
  have thin (μ) : #{ν // RemoteLevel a μ ν} ≤ lift.{u+1} μ := by
    by_contra! wide
    exact wide.not_ge (width _ (remote_frontier_of_wide hr hp hi sep wide))
  obtain ⟨C,light,h⟩ := remote_route hr hp sep inj ok all thin
  obtain ⟨B,hB,tb⟩ := h.table hr hp hi ok all inj sp light
  choose p hp' using fun z : L => all _ z.property
  have e : b ∘ p = Subtype.val := funext hp'
  suffices TransferBook a L from this.system hr hp
  refine ⟨fun _ t => t,B ∘ p,fun z => ?_,?_⟩
  · exact (hp' z) ▸ hB (p z)
  intro U f η ν hu hc ht he
  exact tb U (p ∘ f) η ν hu hc (by rw [← Function.comp_assoc,e]; exact ht) he

/-- A more direct but potentially larger count of relative singletons.
The relevant family is the entire strict upper tail, not the ranks
born on a fixed initial segment. -/
theorem spectral_of_upper_tail_atoms
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (width : ∀ μ ∈ FixedFrontier a, #{ν // SpectralAtom a (Ioi μ) ν} ≤ lift.{u+1} μ) :
    HasSpectralSystem a :=
  spectral_of_remote_levels hr hp sep fun μ ht =>
    (mk_le_mk_of_subset (fun _ h => h.1.atom)).trans (width μ ht)

end InfinitaryCombinatorics.PCF
