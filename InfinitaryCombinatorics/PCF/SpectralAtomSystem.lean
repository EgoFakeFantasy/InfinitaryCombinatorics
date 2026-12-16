import InfinitaryCombinatorics.PCF.SpectralAtomTransfer
import InfinitaryCombinatorics.PCF.SpectralPasting

/-!
# Lifting transfer tables from a family of atoms

No size restriction is put on the selected family. Its atoms need
not exhaust that family.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A partial transfer table on an arbitrary part of the true spectrum. -/
def TransferBook (a : I → Cardinal.{u}) (Λ : Set Cardinal.{u}) : Prop :=
  (∀ ν ∈ Λ, Possible a ν) ∧ ∃ G : Λ → Set I,
    (∀ x, Generates a x.val (G x)) ∧ SpectralTransfer a Subtype.val G

/-- Pull a nested family on the list of atoms back to a table for all
the requested ranks in the original product. -/
theorem SpectralTransfer.lift_atoms (tr : SpectralTransfer a b G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x)
    (ok : ∀ ν ∈ Λ, Possible a ν) (cover : ∀ θ, SpectralAtom a Λ θ → θ ∈ range b)
    (gen : ∀ x, Generates a (b x) (G x))
    (sys : HasSpectralSystem b) : TransferBook a Λ := by
  classical
  obtain ⟨B,hB⟩ := sys
  have reg (x) := (hb x).1
  have all (ν) (h : Possible b ν) :
      ν ∈ range (fun x : {ν // Possible b ν} => x.val) := ⟨⟨ν,h⟩,rfl⟩
  have tb := hB.transfer reg hx (fun x => x.property) all
  have q (z : Λ) : Possible b z.val := by
    obtain ⟨r,U,hu,ht⟩ := ok _ z.property
    have whole : OnSupport a univ z.val := ⟨U,hu,hu.isProper,ht⟩
    obtain ⟨V,hv,_,hc⟩ := (whole.return_atoms z.property hr hp hi hb cover).onSupport
    exact ⟨r,V,hv,hc⟩
  let p (z : Λ) : {ν // Possible b ν} := ⟨z.val,q z⟩
  have tp : SpectralTransfer b Subtype.val (B ∘ p) := by
    intro U f
    exact tb U (p ∘ f)
  refine ⟨ok,fun z => spectralJoin G (B (p z)),fun z =>
    tr.atom_generator hr hp hi hb hx cover gen z.property (hB.generates (p z)),?_⟩
  apply SpectralExpansionBound.transfer _ hr hp (fun z => ok _ z.property)
  intro ν h
  obtain ⟨T,ht⟩ := progressive_generator hr hp h
  exact ⟨T,ht,tr.atom_expansion hr hp hi hb hx cover (fun z => z.property) tp ht.small⟩

end InfinitaryCombinatorics.PCF
