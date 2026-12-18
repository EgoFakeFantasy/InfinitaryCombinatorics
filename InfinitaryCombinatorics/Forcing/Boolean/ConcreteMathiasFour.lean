import InfinitaryCombinatorics.Forcing.Boolean.DominatingCategory
import MathiasProperty

/-! The category split in the classical countable-support Mathias model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory

namespace Iteration
universe u

theoremₛ mathias_cover : Result.{u} Mathias.formula covOne true :=
  small_cover _ Mathias.presentation.projections Mathias.derives_laver_iteration

/-- Read the old MAD and splitting calculation in the same final
model as the new meager cover. -/
theoremₛ mathias_four {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint mathiasMad covOne).formula) :
    Formula.satisfies η (joint largeTwo dominatingFour).formula := by
  obtain ⟨old,small⟩ := (joint_iff η mathiasMad covOne).mp sat
  obtain_dep ⟨w,k,c,P,hd,next,four,_⟩ :=
    (mathiasTwo_sat_l (pairing z) z.1 η).mp (mathias_read z η old).1
  exact (joint_iff η largeTwo dominatingFour).mpr
    ⟨(largeTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,hd,next,four.1,
      families_of_bound z hd.1 hd.2.2.2.1 hd.2.2.2.2.1 four.1⟩,
      dominating_four z η hd next four.1 small⟩

theoremₛ mathias_prior {M : Structure.{1}} (h : M.Models (withSentence mathiasMad)) :
    M.Models mathiasUpperTheory :=
  add_sentence (σ := mathiasTwo) (extend h mathias_read)
    (fun _ hs => .inr (.inr (.inl hs))) (.inl rfl) mathias_upper

end Iteration

def buildMathiasFour := properResult Mathias.formula
  (joint (joint mathiasMad covOne) (joint largeTwo dominatingFour))

def mathiasFourTheory :=
  YesMetaZFC.SetTheory.Theory.insert (joint largeTwo dominatingFour) mathiasUpperTheory

theoremₛ derives_buildMathiasFour : Derives ZFC buildMathiasFour :=
  derives_proper_result _ _ Mathias.presentation.projections
    (Iteration.augment (Iteration.mathias_result.jointly Iteration.mathias_cover)
      Iteration.mathias_four)

theoremₛ mathias_four_model : ∃ M : Structure.{1}, M.Models mathiasFourTheory :=
  Iteration.extend_result Iteration.mathias_result
    ((Iteration.mathias_result.jointly Iteration.mathias_cover).map Iteration.mathias_four)
    Iteration.mathias_prior Mathias.ordered

theorem mathias_four_concrete : Consistent mathiasFourTheory := by
  obtain ⟨_,h⟩ := mathias_four_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
