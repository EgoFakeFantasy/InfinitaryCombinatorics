import InfinitaryCombinatorics.Forcing.Boolean.ConcretePseudo
import LaverSmall

/-! In the Laver extension 𝔭 = 𝔥 = 𝔰 = 𝔰ω = ℵ₁ < 𝔟 = 𝔯 = 𝔠 = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory Characteristics

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate SmallSplit_d / smallSplit_m () bound in M using I :=
  ⟪∃ w k, Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k,w) ∧
    splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k) ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,k)⟫

def smallSplit : Sentence := ⟨smallSplit_m,smallSplit_m_freeClosed⟩
def laverSplitTheory := YesMetaZFC.SetTheory.Theory.insert smallSplit laverPTheory

namespace Iteration
variable {M : Structure.{1}}

theoremₛ small_split (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Laver.smallRows.formula) :
    Formula.satisfies η smallSplit.formula := by
  obtain_dep ⟨w,k,X,hw,one,size,rows,split,ph⟩ :=
    (Laver.smallRows_sat_l (pairing z) z.1 η).mp sat
  have s := split_at z hw split
  exact (smallSplit_sat_l (pairing z) z.1 η).mpr
    ⟨w,k,hw,one,s,omega_at z hw s size rows,ph⟩

/-- Read both parts of a joint assertion in one fixed model. -/
theoremₛ read_joint {σ τ : Sentence} {T : SetTheory.Theory}
    (h : M.Models (withSentence (joint σ τ)))
    (left : M.Models (withSentence σ) → M.Models T) :
    M.Models (YesMetaZFC.SetTheory.Theory.insert τ T) := by
  obtain ⟨l,r⟩ := split_joint h
  refine ⟨h.1,fun s hs => ?_⟩
  rcases hs with eq | other
  · exact r.2 s (.inr eq)
  exact (left l).2 s other

theoremₛ laver_p_prior (h : M.Models (withSentence (joint largeTwo dominatingFour))) :
    M.Models laverPTheory := by
  have four : M.Models laverFourTheory := read_joint h laver_prior
  exact add_sentence (σ := dominatingFour) four
    (fun _ hs => .inr (.inr (.inr (.inr (.inl hs))))) (.inl rfl) p_of_four

theoremₛ laver_split_result : Result.{0} Laver.formula
    (joint (joint (joint (joint largeTwo covOne) dominatingFour) pOne) smallSplit) true :=
  (augment laver_four_result fun z η h =>
    p_of_four z η ((joint_iff η _ dominatingFour).mp h).2).jointly
      (Laver.small_rows.map (read_small (c := Laver.smallRows) fun z η h => ⟨small_split z η h,h⟩))

end Iteration

def buildLaverSplit := properResult Laver.formula
  (joint (joint (joint (joint largeTwo covOne) dominatingFour) pOne) smallSplit)

theoremₛ derives_buildLaverSplit : Derives ZFC buildLaverSplit :=
  derives_proper_result _ _ Laver.presentation.projections Iteration.laver_split_result

theoremₛ laver_split_model : ∃ M : Structure.{1}, M.Models laverSplitTheory := by
  have old : Result.{1} Laver.formula largeTwo true :=
    Iteration.laver_result.map (fun z η h => (Iteration.high_read z η h).1)
  have four := (old.jointly laver_cover).map Iteration.laver_four
  exact Iteration.extend_result (old.jointly four) (Laver.small_rows.map Iteration.small_split)
    Iteration.laver_p_prior Laver.ordered

theorem laver_split_concrete : Consistent laverSplitTheory := by
  obtain ⟨_,h⟩ := laver_split_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
