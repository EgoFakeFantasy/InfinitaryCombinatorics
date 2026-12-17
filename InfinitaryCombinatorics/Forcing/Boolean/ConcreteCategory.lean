import InfinitaryCombinatorics.Forcing.Boolean.ConcreteTight
import CategoryModels

/-! The two finite-support extensions satisfy cov(ℳ) = non(ℳ) = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

def stemCategoryTheory := YesMetaZFC.SetTheory.Theory.insert categoryTwo stemTightTheory

namespace Iteration

/-- Retain all earlier conclusions about this extension when adding
a new calculation. The same iteration and the same generic witness both. -/
theoremₛ extend_result {θ : UnarySchema 2} {σ τ : Sentence} {cs}
    {T : SetTheory.Theory} (old : Result.{1} θ σ cs) (new : Result.{1} θ τ cs)
    (read : ∀ {M : Structure.{1}}, M.Models (withSentence σ) → M.Models T)
    (ordered : Ordered.{1} θ) :
    ∃ N : Structure.{1}, N.Models (YesMetaZFC.SetTheory.Theory.insert τ T) := by
  obtain_dep ⟨N,h⟩ := (old.jointly new).model (long_model _ cs ordered)
  obtain ⟨l,r⟩ := split_joint h
  refine ⟨N,h.1,fun s hs => ?_⟩
  rcases hs with eq | other
  · exact r.2 s (.inr eq)
  exact (read l).2 s other

end Iteration

def buildEDCategory := chainResult EventuallyDifferent.formula (joint Stem.tightModel categoryTwo)
def buildAntiCategory := chainResult AntiLocalization.formula (joint Stem.tightModel categoryTwo)

theoremₛ derives_buildEDCategory : Derives ZFC buildEDCategory :=
  derives_chain_result _ _ EventuallyDifferent.chain (Stem.ed_tight.jointly ed_category)

theoremₛ derives_buildAntiCategory : Derives ZFC buildAntiCategory :=
  derives_chain_result _ _ AntiLocalization.chain (Stem.anti_tight.jointly anti_category)

theoremₛ ed_category_model : ∃ N : Structure.{1}, N.Models stemCategoryTheory :=
  Iteration.extend_result Stem.ed_tight ed_category Iteration.stem_tight_model EventuallyDifferent.ordered

theoremₛ anti_category_model : ∃ N : Structure.{1}, N.Models stemCategoryTheory :=
  Iteration.extend_result Stem.anti_tight anti_category Iteration.stem_tight_model AntiLocalization.ordered

theorem ed_category_concrete : Consistent stemCategoryTheory := by
  obtain ⟨_,h⟩ := ed_category_model
  exact FirstOrderSemantics.consistent_l h

theorem anti_category_concrete : Consistent stemCategoryTheory := by
  obtain ⟨_,h⟩ := anti_category_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
