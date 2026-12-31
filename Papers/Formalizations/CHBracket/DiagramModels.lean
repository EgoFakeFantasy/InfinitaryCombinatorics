import Formalizations.CHBracket.RelativeTowerSentence
import Formalizations.CHBracket.SupplyConsistency

/-!
# A common enumerated ground with the exact Section 9 diagrams

This implication starts with syntactic consistency. The enumeration
of the ground is external, the towers exist in the ground itself.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}
open Cubical.Ramsey.Relative

theorem countable_diagrams (h : Consistent countableTheory) :
    ∃ M : Structure.{1}, M.Models countableTheory ∧ Enumerated M ∧ Diagrams M := by
  obtain ⟨N,n,e⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  exact ⟨N,n,e,diagrams z (n.2 _ (.inl rfl))⟩

theorem consistent_diagrams (h : Consistent strongTheory) :
    ∃ M : Structure.{1}, M.Models strongTheory ∧ M.Models countableTheory ∧
      Enumerated M ∧ Diagrams M := by
  obtain ⟨N,n,e⟩ := ground (.inr (.zf .extensionality)) h
  have z : N.Models ZFC := ⟨n.1,fun _ a => n.2 _ (.inr a)⟩
  have s := FirstOrderSemantics.sound_l n derive_supply
  exact ⟨N,n,insert_model z s,e,diagrams z s⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
