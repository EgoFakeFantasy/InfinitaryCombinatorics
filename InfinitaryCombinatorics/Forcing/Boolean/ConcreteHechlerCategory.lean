import InfinitaryCombinatorics.Forcing.Boolean.ConcreteCategory
import CategoryHechler

/-! The four category values and all the family calculations in one Hechler model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

def highCategoryTheory := YesMetaZFC.SetTheory.Theory.insert allLarge familyTheory
def buildHechlerCategory := chainResult Hechler.formula (joint largeTwo allLarge)

/-- An object-language forcing assertion over any CH ground. -/
theoremₛ derives_buildHechlerCategory : Derives ZFC buildHechlerCategory :=
  derives_chain_result _ _ Hechler.chain
    ((Iteration.high_small Iteration.hechler_result).jointly hechler_category)

theoremₛ hechler_category_model : ∃ N : Structure.{1}, N.Models highCategoryTheory :=
  Iteration.extend_result
    (Iteration.hechler_result.map (σ := largeTwo) (fun z η sat => (Iteration.high_read z η sat).1))
    hechler_category (fun h => Iteration.extend h Iteration.families_read) Hechler.ordered

theorem hechler_category_concrete : Consistent highCategoryTheory := by
  obtain ⟨_,h⟩ := hechler_category_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
