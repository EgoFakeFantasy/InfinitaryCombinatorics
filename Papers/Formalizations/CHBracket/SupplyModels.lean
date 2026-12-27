import Formalizations.CHBracket.StandardSupply

/-!
# The two pure large-cardinal theories and the two forcing predictions

The source reduction works for every model of the antecedent. The
forcing predictions in this file are verified in the full universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal Cubical Cubical.Ramsey

variable {κ : Cardinal.{0}}
open CountableModels CountableModels.SetForcing Constructible.Universe
variable {M : Structure.{1}}

open Cubical.Ramsey.Axiomatization Cubical.Ramsey.Relative

theorem supply_sentence : V.{0}.SatisfiesSentence hasSupply ↔
    ∃ κ : Cardinal.{0}, SectionNine κ :=
  (Graph.sentence _).symm.trans Standard.supply_sentence

theorem supply_forces : V.{0}.SatisfiesSentence (implies hasSupply alternatives) := by
  rw [implication_at]
  intro k
  obtain ⟨_,h⟩ := supply_sentence.mp k
  exact (Graph.sentence _).mp (options_of_supply (sectionNine_iff_supply.mp h))

theorem supply_extensions (h : SectionNine κ) : Extensions countableTheory :=
  extensions_of_supply (sectionNine_iff_supply.mp h)
    (insert_model YesMetaZFC.Model.SmallGraph.sg_project_zfc (supply_sentence.mpr ⟨κ,h⟩))

theorem supply_answer (h : V.{0}.SatisfiesSentence hasSupply) :
    Extensions countableTheory ∧ Consistent (add alternatives countableTheory) ∧
      Fork countableTheory ∧ Separation := by
  obtain ⟨_,a⟩ := supply_sentence.mp h
  have z := insert_model YesMetaZFC.Model.SmallGraph.sg_project_zfc h
  have c := FirstOrderSemantics.consistent_l (insert_model z ((implication_at _ _).mp supply_forces h))
  exact ⟨supply_extensions a,c,fork (fun _ k => .inr k) c⟩

theorem same_ground (h : IsStronglyRamsey κ) :
    Extensions (add hasSupply (add alternatives strongTheory)) := by
  have z := YesMetaZFC.Model.SmallGraph.sg_project_zfc
  have s := stronglyRamsey_sentence.mpr ⟨κ,h⟩
  exact extensions_of_supply (stronglyRamsey_iff_supply.mp h)
    (insert_model (insert_model (insert_model z s) ((implication_at _ _).mp strong_forces s))
      (reduce_source z s))

end InfinitaryCombinatorics.Formalizations.CHBracket.Object.Joint
end
