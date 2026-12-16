import InfinitaryCombinatorics.PCF.SpectralDiagonalRoute

/-!
# No width condition at high-cofinality fixed points

The hypothesis counts only the least occurrences at which tests
chosen independently at each coordinate obstruct all lower exits.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- One full-spectrum family, allowing arbitrarily many singular
fixed points as well as unbounded finite routing depths. -/
theorem spectral_of_demand_levels
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (width : ∀ μ ∈ FixedFrontier a, μ.ord.cof ≤ #I → #{ν // DemandLevel a μ ν} ≤ lift.{u+1} μ) :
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
  have thin (μ) : #{ν // DemandLevel a μ ν} ≤ lift.{u+1} μ := by
    by_contra! wide
    have rich : lift.{u+1} μ < #{ν // TerminalRank a μ ν} :=
      wide.trans_le (mk_le_of_injective (f := fun x : {ν // DemandLevel a μ ν} =>
        (⟨x.val,x.property.1.terminal⟩ : {ν // TerminalRank a μ ν}))
        (fun _ _ e => Subtype.ext (congrArg (fun t : {ν // TerminalRank a μ ν} => t.val) e)))
    obtain ⟨⟨ν,h⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt wide).ne'
    exact wide.not_ge (width _ (terminal_frontier_of_wide hr hp hi rich) (h.1.short hr hp))
  obtain ⟨C,light,h⟩ := diagonal_route hr hp sep inj ok all thin
  obtain ⟨R,route,paid⟩ := h.control hr hp hi ok all inj sp light
  obtain ⟨hB,tb⟩ := paid.flexible_table route hr hp all ok
  choose p hp' using fun z : L => all _ z.property
  have e : b ∘ p = Subtype.val := funext hp'
  suffices TransferBook a L from this.system hr hp
  refine ⟨fun _ t => t,flexibleRow a b R ∘ p,fun z => ?_,?_⟩
  · exact (hp' z) ▸ hB (p z)
  intro U f η ν hu hc ht he
  exact tb U (p ∘ f) η ν hu hc (by rw [← Function.comp_assoc,e]; exact ht) he

end InfinitaryCombinatorics.PCF
