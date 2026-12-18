import InfinitaryCombinatorics.Forcing.Boolean.DominatingCategory

/-! Laver's model with small category covering and large uniformity. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory

namespace Iteration

theoremₛ laver_four {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint largeTwo covOne).formula) :
    Formula.satisfies η dominatingFour.formula := by
  obtain ⟨old,small⟩ := (joint_iff η largeTwo covOne).mp sat
  obtain_dep ⟨_,_,_,_,hd,next,b,_⟩ := (largeTwo_sat_l (pairing z) z.1 η).mp old
  exact dominating_four z η hd next b small

theoremₛ laver_prior {M : Structure.{1}} (h : M.Models (withSentence largeTwo)) :
    M.Models laverUpperTheory := by
  have old : M.Models familyTheory := extend h families_read
  exact add_sentence (σ := largeTwo) old (fun _ hs => .inr (.inr (.inl hs)))
    (.inr (.inr (.inr rfl))) large_upper

end Iteration

def buildLaverFour := properResult Laver.formula (joint (joint largeTwo covOne) dominatingFour)
def laverFourTheory := YesMetaZFC.SetTheory.Theory.insert dominatingFour laverUpperTheory

theoremₛ derives_buildLaverFour : Derives ZFC buildLaverFour :=
  derives_proper_result _ _ Laver.presentation.projections
    (Iteration.augment ((Iteration.high_small Iteration.laver_result).jointly laver_cover)
      Iteration.laver_four)

theoremₛ laver_four_model : ∃ M : Structure.{1}, M.Models laverFourTheory := by
  have old : Result.{1} Laver.formula largeTwo true :=
    Iteration.laver_result.map (fun z η h => (Iteration.high_read z η h).1)
  exact Iteration.extend_result old ((old.jointly laver_cover).map Iteration.laver_four)
    Iteration.laver_prior Laver.ordered

theorem laver_four_concrete : Consistent laverFourTheory := by
  obtain ⟨_,h⟩ := laver_four_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
