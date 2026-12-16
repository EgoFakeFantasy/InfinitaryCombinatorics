import InfinitaryCombinatorics.PCF.SpectralHitting
import InfinitaryCombinatorics.PCF.FirstSupportCut

/-!
# Singleton traces in a family

A rank may count as an atom even when it is also produced on some
different support by lower ranks. The singleton requirement concerns
one actual restriction, not a generating set for the whole product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A rank that occurs alone in the selected family on some support. -/
def SpectralAtom (a : I → Cardinal.{u}) (Λ : Set Cardinal.{u}) (ν : Cardinal.{u}) : Prop :=
  ν ∈ Λ ∧ ∃ S, OnSupport a S ν ∧ ∀ θ, θ ∈ Λ → OnSupport a S θ → θ = ν

theorem SpectralAtom.possible (h : SpectralAtom a Λ ν)
    (hr : ∀ i, (a i).IsRegular) : Possible a ν := by
  obtain ⟨_,S,hs,_⟩ := h
  have reg := ((possible_restrict_iff hr S).mpr hs).1
  obtain ⟨U,hu,_,ht⟩ := hs
  exact ⟨reg,U,hu,ht⟩

/-- Any support reaching in the selected family carries such a rank. -/
theorem OnSupport.atom (h : OnSupport a T ν) (high : ν ∈ Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    ∃ θ, SpectralAtom a Λ θ ∧ OnSupport a T θ := by
  obtain ⟨ρ,⟨hi,hit⟩,least⟩ := Cardinal.lt_wf.has_min {ρ | ρ ∈ Λ ∧ OnSupport a T ρ}
    ⟨ν,high,h⟩
  have ok : Possible a ρ := by
    have reg := ((possible_restrict_iff hr T).mpr hit).1
    obtain ⟨U,hu,_,ht⟩ := hit
    exact ⟨reg,U,hu,ht⟩
  obtain ⟨B,hB⟩ := progressive_generator hr hp ok
  have part := (hit.split B).resolve_right fun p =>
    hB.not_on_compl hr hp (p.mono (fun _ hi => hi.2))
  refine ⟨ρ,⟨hi,T ∩ B,part,fun θ high hs => ?_⟩,hit⟩
  exact (Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hB.small θ
    (hs.mono inter_subset_right))).antisymm
      (le_of_not_gt (least θ ⟨high,hs.mono inter_subset_left⟩))

end InfinitaryCombinatorics.PCF
