import InfinitaryCombinatorics.PCF.SpectralAtomReturn
import InfinitaryCombinatorics.PCF.SpectralTransfer

/-!
# Transporting generators on the atom list

The upper bound uses transfer. Generation in the other direction
uses the trace of the complement of this very union.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Pull a set of labels back by taking the union of their rows. -/
def spectralJoin (G : X → Set I) (D : Set X) : Set I :=
  {i | ∃ x ∈ D, i ∈ G x}

theorem SpectralTransfer.join_small (tr : SpectralTransfer a b G)
    (hr : ∀ i, (a i).IsRegular) (hd : ∀ x, (b x).IsRegular) (hw : ∀ x, #I < b x)
    {D : Set X} (small : (belowIdeal b θ).Small (· ∈ D)) :
    (belowIdeal a θ).Small (· ∈ (spectralJoin G D)) := by
  apply (belowIdeal a _).subset_small (tr.cross_small hr hd hw small)
  rintro i ⟨x,hx,hi⟩
  exact ⟨x,subset_pcfClosure hd D hx,hi⟩

/-- No simultaneous list of witnesses in the lower spectrum is needed. -/
theorem SpectralTransfer.atom_generator (tr : SpectralTransfer a b G)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hb : ∀ x, Possible a (b x)) (hx : ∀ x, #X < b x)
    (cover : ∀ θ, SpectralAtom a Λ θ → θ ∈ range b)
    (gen : ∀ x, Generates a (b x) (G x)) {D : Set X}
    (high : ν ∈ Λ) (hD : Generates b ν D) :
    Generates a ν (spectralJoin G D) := by
  have hw (x) : #I < b x := by
    obtain ⟨i,h⟩ := (hb x).lower hr
    exact (hp i).trans_le h
  have reg (x) := (hb x).1
  apply generator_of_ultra hr hp (tr.join_small hr reg hw hD.small)
  intro U hu ht miss
  have out : OnSupport a (spectralJoin G D)ᶜ ν :=
    ⟨U,hu,fun h => hu.not_small_and_compl_small _ ⟨miss,h⟩,ht⟩
  apply hD.not_on_compl reg hx
  apply (out.return_atoms high hr hp hi hb cover).onSupport.mono
  intro x h hx'
  exact (gen x).not_on_compl hr hp
    (h.mono fun i hn e => hn ⟨x,hx',e⟩)

end InfinitaryCombinatorics.PCF
