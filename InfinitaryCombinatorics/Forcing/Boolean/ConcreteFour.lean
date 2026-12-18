import InfinitaryCombinatorics.Forcing.Boolean.ConcreteCategory
import CategoryFour

/-! All four category characteristics in the ED and anti-localization extensions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

def stemFourTheory := YesMetaZFC.SetTheory.Theory.insert four stemCategoryTheory

namespace Iteration

theoremₛ category_four_model {M : Structure.{1}} (h : M.Models (withSentence combined)) :
    M.Models stemFourTheory := by
  obtain ⟨l,r⟩ := split_joint (σ := Stem.tightModel) (τ := four) h
  have prev := stem_tight_model l
  have two := consequence (τ := categoryTwo) r read_two
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | eq | old
  · exact r.2 s (.inr eq)
  · exact two.2 s (.inr eq)
  exact prev.2 s old

theoremₛ realize_four {θ : UnarySchema 2} (proof : Result.{1} θ combined false)
    (ordered : Ordered.{1} θ) : ∃ N : Structure.{1}, N.Models stemFourTheory := by
  obtain_dep ⟨N,h⟩ := proof.model (long_model _ false ordered)
  exact ⟨N,category_four_model h⟩

end Iteration

def buildEDFour := chainResult EventuallyDifferent.formula combined
def buildAntiFour := chainResult AntiLocalization.formula combined

theoremₛ derives_buildEDFour : Derives ZFC buildEDFour :=
  derives_chain_result _ _ EventuallyDifferent.chain ed_four

theoremₛ derives_buildAntiFour : Derives ZFC buildAntiFour :=
  derives_chain_result _ _ AntiLocalization.chain anti_four

theorem ed_four_concrete : Consistent stemFourTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_four ed_four EventuallyDifferent.ordered
  exact FirstOrderSemantics.consistent_l h

theorem anti_four_concrete : Consistent stemFourTheory := by
  obtain ⟨_,h⟩ := Iteration.realize_four anti_four AntiLocalization.ordered
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
