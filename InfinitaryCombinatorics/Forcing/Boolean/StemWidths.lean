import InfinitaryCombinatorics.Forcing.Boolean.TreeCategory

/-! Consequences in the same ED, anti-localization and Hechler histories. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

def mixedTheory := YesMetaZFC.SetTheory.Theory.insert mixedLocal stemFourTheory
def hechlerWidthsTheory := YesMetaZFC.SetTheory.Theory.insert hechlerWidths highCategoryTheory

namespace Iteration
variable {M : Structure.{1}}

theoremₛ mixed_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η combined.formula) :
    Formula.satisfies η mixedLocal.formula :=
  mixed_local z η ((joint_iff η Stem.tightModel four).mp sat).1

theoremₛ mixed_model {θ : UnarySchema 2} (old : Result.{1} θ combined false)
    (ordered : Ordered.{1} θ) : ∃ M : Structure.{1}, M.Models mixedTheory :=
  extend_result old (old.map mixed_read) category_four_model ordered

theoremₛ hechler_category_read (h : M.Models (withSentence (joint largeTwo allLarge))) :
    M.Models highCategoryTheory := by
  obtain ⟨l,r⟩ := split_joint h
  have prev := extend l families_read
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | old
  · exact r.2 s (.inr eq)
  exact prev.2 s old

end Iteration

def buildEDMixed := chainResult EventuallyDifferent.formula (joint combined mixedLocal)
def buildAntiMixed := chainResult AntiLocalization.formula (joint combined mixedLocal)
def buildHechlerWidths := chainResult Hechler.formula (joint (joint largeTwo allLarge) hechlerWidths)

theoremₛ derives_buildEDMixed : Derives ZFC buildEDMixed :=
  derives_chain_result _ _ EventuallyDifferent.chain (Iteration.augment ed_four Iteration.mixed_read)

theoremₛ derives_buildAntiMixed : Derives ZFC buildAntiMixed :=
  derives_chain_result _ _ AntiLocalization.chain (Iteration.augment anti_four Iteration.mixed_read)

theoremₛ derives_buildHechlerWidths : Derives ZFC buildHechlerWidths :=
  derives_chain_result _ _ Hechler.chain
    (Iteration.augment ((Iteration.high_small Iteration.hechler_result).jointly hechler_category)
      Iteration.hechler_widths)

theorem ed_mixed_model : ∃ M : Structure.{1}, M.Models mixedTheory :=
  Iteration.mixed_model ed_four EventuallyDifferent.ordered

theorem anti_mixed_model : ∃ M : Structure.{1}, M.Models mixedTheory :=
  Iteration.mixed_model anti_four AntiLocalization.ordered

theoremₛ hechler_widths_model : ∃ M : Structure.{1}, M.Models hechlerWidthsTheory := by
  have old : Result.{1} Hechler.formula (joint largeTwo allLarge) false :=
    (Iteration.hechler_result.map (σ := largeTwo)
      (fun z η sat => (Iteration.high_read z η sat).1)).jointly hechler_category
  exact Iteration.extend_result old (old.map Iteration.hechler_widths)
    Iteration.hechler_category_read Hechler.ordered

theorem ed_mixed_concrete : Consistent mixedTheory := by
  obtain ⟨_,h⟩ := ed_mixed_model
  exact FirstOrderSemantics.consistent_l h

theorem anti_mixed_concrete : Consistent mixedTheory := by
  obtain ⟨_,h⟩ := anti_mixed_model
  exact FirstOrderSemantics.consistent_l h

theorem hechler_widths_concrete : Consistent hechlerWidthsTheory := by
  obtain ⟨_,h⟩ := hechler_widths_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
