import InfinitaryCombinatorics.PCF.SpectralRelayJump

/-!
# A full-spectrum conclusion in original-product terms

At the first exceptional cut count only relatively isolated labels.
At a higher singular fixed point the count of the full first cohort
matters only if these isolated labels accumulate there.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- A joint jump requires a second fixed point strictly below the
size of the original first cohort, approached by its relative atoms. -/
theorem JointTraceJump.obstruction (h : JointTraceJump a μ) :
    ∃ χ ∈ FixedFrontier a, μ < χ ∧ lift.{u+1} χ < #{ν // FirstTrace a μ ν} ∧
      ∀ ρ < χ, ∃ ν, FirstAtom a μ ν ∧ ρ < ν ∧ ν < χ := by
  obtain ⟨χ,X,b,lt,p,_,_,eq,w,_,big⟩ := h
  refine ⟨χ,p,lt,big.trans_le (mk_le_mk_of_subset (fun _ t => t.1)),?_⟩
  intro ρ lo
  obtain ⟨x,l,r⟩ := w.1.2 ρ lo
  exact ⟨_,eq.subset (mem_range_self x),l,r⟩

/-- A sufficient condition entirely on the original product. Both
inner and outer labels range over the full original spectrum. -/
theorem spectral_of_atom_frontiers (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (width : ∀ μ, WideTrace a μ → #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ)
    (barrier : ∀ μ, WideTrace a μ → ∀ χ ∈ FixedFrontier a, μ < χ →
      (∀ ρ < χ, ∃ ν, FirstAtom a μ ν ∧ ρ < ν ∧ ν < χ) →
      #{ν // FirstTrace a μ ν} ≤ lift.{u+1} χ) :
    HasSpectralSystem a := by
  by_contra bad
  obtain ⟨μ,w,large|joint⟩ := spectral_joint_jump hr hp (fun h => bad h.2)
  · exact large.not_ge (width μ w)
  obtain ⟨χ,p,l,big,acc⟩ := joint.obstruction
  exact big.not_ge (barrier _ w _ p l acc)

end InfinitaryCombinatorics.PCF
