import InfinitaryCombinatorics.PCF.SpectralAtomGenerator

/-!
# Expansion bounds along the return

The loaded set is measured twice. First the expansion on the atom
list is small in its own threshold ideal. The second bound transports
that same expanded set to the original product.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Compose through an intermediate progressive list of labels.
The size of the full upper spectrum does not enter. -/
theorem SpectralTransfer.atom_expansion (tr : SpectralTransfer a b G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x)
    (cover : ∀ θ, SpectralAtom a Λ θ → θ ∈ range b)
    (hd : ∀ y, d y ∈ Λ) (tc : SpectralTransfer b d C)
    (small : (belowIdeal a θ).Small (· ∈ T)) :
    (belowIdeal a θ).Small (· ∈ (spectralExpansion a d (fun y => spectralJoin G (C y)) T)) := by
  have hw (x) : #I < b x := by
    obtain ⟨i,h⟩ := (hb x).lower hr
    exact (hp i).trans_le h
  have reg (x) := (hb x).1
  let D := {x | OnSupport a T (b x)}
  have sm : (belowIdeal b θ).Small (· ∈ D) :=
    (below_iff_onSupport reg).mpr (fun ν hv => (below_iff_onSupport hr).mp small ν
      (hv.trace_pullback hr hp hb hx))
  apply (belowIdeal a _).subset_small
    (tr.join_small hr reg hw (tc.expansion_small reg hx sm))
  rintro i ⟨y,hy,x,hx',hix⟩
  exact ⟨x,⟨y,(hy.return_atoms (hd y) hr hp hi hb cover).onSupport,hx'⟩,hix⟩

end InfinitaryCombinatorics.PCF
