import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLaverSplit
import MathiasDenseValue

/-! A strict separation of the pseudointersection and distributivity numbers in one Mathias extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory Characteristics

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate PHGap_d / phGap_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ k ∈ c ∧ pAt_sat_l(w,k) ∧ hAt_sat_l(w,c)⟫

def phGap : Sentence := ⟨phGap_m,phGap_m_freeClosed⟩

def mathiasDenseTheory := YesMetaZFC.SetTheory.Theory.insert phGap
  (YesMetaZFC.SetTheory.Theory.insert Mathias.hTwo mathiasPTheory)

namespace Iteration

variable {M : Structure.{1}}

/-- Align the Hartogs numbers used in both calculations before
forming the strict comparison in the membership language. -/
theoremₛ ph_gap (z : M.Models ZFC) (η : Env M 0)
    (lo : Formula.satisfies η pOne.formula)
    (hi : Formula.satisfies η Mathias.hTwo.formula) :
    Formula.satisfies η phGap.formula := by
  obtain_dep ⟨v,l,hv,first,p⟩ := (pOne_sat_l (pairing z) z.1 η).mp lo
  obtain_dep ⟨w,k,c,P,base,_,h⟩ := (Mathias.hTwo_sat_l (pairing z) z.1 η).mp hi
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first z base.1 base.2.1 hv first
  subst v l
  have lt := (successor_facts z base.1 base.2.1 base.2.2.1).2.1
  exact (phGap_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base,lt,p,h⟩

theoremₛ mathias_p_prior
    (h : M.Models (withSentence (joint mathiasMad (joint largeTwo dominatingFour)))) :
    M.Models mathiasPTheory := by
  have four : M.Models mathiasFourTheory := read_joint h mathias_prior
  exact add_sentence (σ := joint largeTwo dominatingFour) four
    (fun _ hs => .inr (.inr (.inr (.inr (.inl hs))))) (.inl rfl) mathias_p

def mathiasPH := joint (joint (joint (joint mathiasMad covOne)
  (joint largeTwo dominatingFour)) pOne) Mathias.hTwo

theoremₛ mathias_dense_result : Result.{0} Mathias.formula (joint mathiasPH phGap) true := by
  have old := augment (τ := pOne) mathias_four_result fun z η h =>
    mathias_p z η ((joint_iff η _ (joint largeTwo dominatingFour)).mp h).2
  apply augment (old.jointly Mathias.high_h)
  intro N z η sat
  obtain ⟨prev,high⟩ := (joint_iff η _ Mathias.hTwo).mp sat
  exact ph_gap z η ((joint_iff η _ pOne).mp prev).2 high

end Iteration

def buildMathiasDense := properResult Mathias.formula (joint Iteration.mathiasPH phGap)

theoremₛ derives_buildMathiasDense : Derives ZFC buildMathiasDense :=
  derives_proper_result _ _ Mathias.presentation.projections Iteration.mathias_dense_result

def mathiasDensePackage :=
  joint (joint (joint mathiasMad (joint largeTwo dominatingFour)) Mathias.hTwo) phGap

theoremₛ Iteration.mathias_dense_terminal :
    Result.{1} Mathias.formula mathiasDensePackage true := by
  have four := (Iteration.mathias_result.jointly Iteration.mathias_cover).map Iteration.mathias_four
  have old := Iteration.mathias_result.jointly four
  have split : Result.{1} Mathias.formula phGap true :=
    (four.jointly Mathias.high_h).map fun z η sat => by
      obtain ⟨base,high⟩ := (joint_iff η _ Mathias.hTwo).mp sat
      exact Iteration.ph_gap z η (Iteration.mathias_p z η base) high
  exact (old.jointly Mathias.high_h).jointly split

theoremₛ Iteration.mathias_dense_prior {M : Structure.{1}}
    (h : M.Models (withSentence mathiasDensePackage)) : M.Models mathiasDenseTheory :=
  Iteration.read_joint h fun a => Iteration.read_joint a Iteration.mathias_p_prior

theoremₛ mathias_dense_model : ∃ M : Structure.{1}, M.Models mathiasDenseTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.mathias_dense_terminal.model (long_model _ true Mathias.ordered)
  exact ⟨M,Iteration.mathias_dense_prior h⟩

theorem mathias_dense_concrete : Consistent mathiasDenseTheory := by
  obtain ⟨_,h⟩ := mathias_dense_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
