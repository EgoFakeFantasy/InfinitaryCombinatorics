import InfinitaryCombinatorics.Forcing.Boolean.ConcreteMathiasFour
import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLaverFour
import PseudoCategory

/-! The small pseudointersection number in the Laver and Mathias extensions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory Characteristics

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate POne_d / pOne_m () bound in M using I :=
  ⟪∃ w k, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧ pAt_sat_l(w,k)⟫

def pOne : Sentence := ⟨pOne_m,pOne_m_freeClosed⟩

namespace Iteration

theoremₛ p_of_four {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η dominatingFour.formula) :
    Formula.satisfies η pOne.formula := by
  obtain_dep ⟨w,k,_,_,_,_,base,spec,_⟩ := (dominatingFour_sat_l (pairing z) z.1 η).mp sat
  exact (pOne_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,base.1,base.2.1,Pseudo.p_of_small_cover z base.1 spec.1 base.2.1 spec.2.2.1⟩

theoremₛ mathias_p {M : Structure.{1}} (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint largeTwo dominatingFour).formula) :
    Formula.satisfies η pOne.formula :=
  p_of_four z η ((joint_iff η largeTwo dominatingFour).mp sat).2

theoremₛ laver_four_result : Result.{0} Laver.formula
    (joint (joint largeTwo covOne) dominatingFour) true :=
  augment ((high_small laver_result).jointly laver_cover) laver_four

theoremₛ mathias_four_result : Result.{0} Mathias.formula
    (joint (joint mathiasMad covOne) (joint largeTwo dominatingFour)) true :=
  augment (mathias_result.jointly mathias_cover) mathias_four

end Iteration

def buildLaverP := properResult Laver.formula
  (joint (joint (joint largeTwo covOne) dominatingFour) pOne)

def buildMathiasP := properResult Mathias.formula
  (joint (joint (joint mathiasMad covOne) (joint largeTwo dominatingFour)) pOne)

theoremₛ derives_buildLaverP : Derives ZFC buildLaverP :=
  derives_proper_result _ _ Laver.presentation.projections
    (Iteration.augment Iteration.laver_four_result fun z η h =>
      Iteration.p_of_four z η ((joint_iff η _ dominatingFour).mp h).2)

theoremₛ derives_buildMathiasP : Derives ZFC buildMathiasP :=
  derives_proper_result _ _ Mathias.presentation.projections
    (Iteration.augment Iteration.mathias_four_result fun z η h =>
      Iteration.mathias_p z η ((joint_iff η _ (joint largeTwo dominatingFour)).mp h).2)

def laverPTheory := YesMetaZFC.SetTheory.Theory.insert pOne laverFourTheory
def mathiasPTheory := YesMetaZFC.SetTheory.Theory.insert pOne mathiasFourTheory

theoremₛ laver_p_model : ∃ M : Structure.{1}, M.Models laverPTheory := by
  obtain ⟨M,h⟩ := laver_four_model
  exact ⟨M,Iteration.add_sentence (σ := dominatingFour) h
    (fun _ hs => .inr (.inr (.inr (.inr (.inl hs))))) (.inl rfl) Iteration.p_of_four⟩

theoremₛ mathias_p_model : ∃ M : Structure.{1}, M.Models mathiasPTheory := by
  obtain ⟨M,h⟩ := mathias_four_model
  exact ⟨M,Iteration.add_sentence (σ := joint largeTwo dominatingFour) h
    (fun _ hs => .inr (.inr (.inr (.inr (.inl hs))))) (.inl rfl) Iteration.mathias_p⟩

theorem laver_p_concrete : Consistent laverPTheory := by
  obtain ⟨_,h⟩ := laver_p_model
  exact FirstOrderSemantics.consistent_l h

theorem mathias_p_concrete : Consistent mathiasPTheory := by
  obtain ⟨_,h⟩ := mathias_p_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
