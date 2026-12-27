import Formalizations.CHBracket.PowerPreservation

/-!
# A measurable cardinal is strongly Ramsey

A nonprincipal κ-complete ultrafilter suffices. The simultaneous hull
construction includes any one parameter of hereditary size at most κ.
In particular it includes every prescribed subset of the initial ordinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Ramsey Ramsey.Reflection

variable {κ : Cardinal.{0}}

/-- Embedding witnesses may contain an arbitrary parameter from H(κ⁺). -/
theorem MeasureAt.reflect (m : MeasureAt κ) (x : Ramsey.Z) (h : Light κ x) :
    ∃ C : Witness κ, x ∈ C.W.U := by
  obtain ⟨S,u⟩ := samples m ⟨x,h⟩
  exact ⟨S.witness,S.src_hit u⟩

theorem MeasureAt.stronglyRamsey (m : MeasureAt κ) : IsStronglyRamsey κ :=
  ⟨m.unc,fun x e => m.reflect x ((light_k m.unc.le).sub m.unc.le e)⟩

theorem IsMeasurable.stronglyRamsey (h : IsMeasurable κ) : IsStronglyRamsey κ :=
  h.some.stronglyRamsey

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
end
