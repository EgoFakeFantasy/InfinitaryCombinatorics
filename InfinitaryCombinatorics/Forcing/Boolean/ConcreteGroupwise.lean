import InfinitaryCombinatorics.Forcing.Boolean.ConcreteLaverSplit
import InfinitaryCombinatorics.Forcing.Boolean.MillerUniformity
import RecordModels

/-! Miller and Laver both give 𝔭 = 𝔥 = 𝔰 = 𝔰ω = ℵ₁ < 𝔤 = 𝔠 = ℵ₂. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open Definable BaireCategory Characteristics Characteristics.Groupwise

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate GGap_d / gGap_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ k ∈ c ∧
    pAt_sat_l(w,k) ∧ hAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧ omegaSplitAt_sat_l(w,k) ∧
    gAt_sat_l(w,c) ∧ GroupwiseTrees.diagonal_sat_l(w,k)⟫

def gGap : Sentence := ⟨gGap_m,gGap_m_freeClosed⟩

def millerGroupwiseTheory := YesMetaZFC.SetTheory.Theory.insert gGap millerFourTheory
def laverGroupwiseTheory := YesMetaZFC.SetTheory.Theory.insert gGap laverSplitTheory

namespace Iteration
variable {M : Structure.{1}}

theoremₛ miller_split (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η millerDense.formula) :
    Formula.satisfies η smallSplit.formula := by
  obtain_dep ⟨w,k,_,_,hd,next,four,rows,_,ph⟩ := (millerDense_sat_l (pairing z) z.1 η).mp sat
  have base := to_base z hd next
  exact (smallSplit_sat_l (pairing z) z.1 η).mpr ⟨w,k,base.1,base.2.1,four.2.1,rows,ph⟩

/-- The splitting family and the diagonal refer to the very same
natural numbers and first uncountable cardinal in this extension. -/
theoremₛ g_gap (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η (joint smallSplit GroupwiseTrees.gTwo).formula) :
    Formula.satisfies η gGap.formula := by
  obtain ⟨low,high⟩ := (joint_iff η smallSplit GroupwiseTrees.gTwo).mp sat
  obtain_dep ⟨v,j,hv,one,s,rows,p,h⟩ := (smallSplit_sat_l (pairing z) z.1 η).mp low
  obtain_dep ⟨w,k,c,P,base,all,g⟩ := (GroupwiseTrees.gTwo_sat_l (pairing z) z.1 η).mp high
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first z base.1 base.2.1 hv one
  subst v j
  have lt := (successor_facts z base.1 base.2.1 base.2.2.1).2.1
  exact (gGap_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,base,lt,p,h,s,rows,g,all⟩

def millerRows := joint (joint millerDense nonOne) millerFour
def laverRows := joint (joint (joint (joint largeTwo covOne) dominatingFour) pOne) smallSplit

theoremₛ miller_g_result : Result.{0} Miller.formula
    (joint (joint millerRows GroupwiseTrees.gTwo) gGap) true := by
  have old := augment (miller_lower_result.jointly miller_uniformity) miller_four
  apply augment (old.jointly GroupwiseTrees.miller_high)
  intro N z η sat
  obtain ⟨prev,high⟩ := (joint_iff η millerRows GroupwiseTrees.gTwo).mp sat
  have dense := ((joint_iff η millerDense nonOne).mp ((joint_iff η _ millerFour).mp prev).1).1
  exact g_gap z η ((joint_iff η smallSplit _).mpr ⟨miller_split z η dense,high⟩)

theoremₛ laver_g_result : Result.{0} Laver.formula
    (joint (joint laverRows GroupwiseTrees.gTwo) gGap) true := by
  apply augment (laver_split_result.jointly GroupwiseTrees.laver_high)
  intro N z η sat
  obtain ⟨prev,high⟩ := (joint_iff η laverRows GroupwiseTrees.gTwo).mp sat
  exact g_gap z η ((joint_iff η smallSplit _).mpr ⟨((joint_iff η _ smallSplit).mp prev).2,high⟩)

end Iteration

def buildMillerGroupwise := properResult Miller.formula
  (joint (joint Iteration.millerRows GroupwiseTrees.gTwo) gGap)
def buildLaverGroupwise := properResult Laver.formula
  (joint (joint Iteration.laverRows GroupwiseTrees.gTwo) gGap)

theoremₛ derives_buildMillerGroupwise : Derives ZFC buildMillerGroupwise :=
  derives_proper_result _ _ Miller.presentation.projections Iteration.miller_g_result

theoremₛ derives_buildLaverGroupwise : Derives ZFC buildLaverGroupwise :=
  derives_proper_result _ _ Laver.presentation.projections Iteration.laver_g_result

def millerGroupwisePackage := joint (joint millerJoint millerFour) gGap

theoremₛ Iteration.miller_g_terminal : Result.{1} Miller.formula millerGroupwisePackage true := by
  have old : Result.{1} Miller.formula millerDense true :=
    Iteration.miller_result.map (fun z η sat =>
      Iteration.miller_dense z η (Iteration.miller_read z η sat).1)
  have four := (old.jointly miller_uniformity).map Iteration.miller_four
  have gap := ((old.map Iteration.miller_split).jointly GroupwiseTrees.miller_high).map Iteration.g_gap
  exact (Iteration.miller_result.jointly four).jointly gap

theoremₛ Iteration.miller_g_prior {M : Structure.{1}}
    (h : M.Models (withSentence millerGroupwisePackage)) : M.Models millerGroupwiseTheory :=
  Iteration.read_joint h fun a => Iteration.read_joint a Iteration.miller_prior

theoremₛ miller_groupwise_model : ∃ M : Structure.{1}, M.Models millerGroupwiseTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.miller_g_terminal.model (long_model _ true Miller.ordered)
  exact ⟨M,Iteration.miller_g_prior h⟩

def laverGroupwisePackage :=
  joint (joint (joint largeTwo dominatingFour) smallSplit) gGap

theoremₛ Iteration.laver_g_terminal : Result.{1} Laver.formula laverGroupwisePackage true := by
  have old : Result.{1} Laver.formula largeTwo true :=
    Iteration.laver_result.map (fun z η h => (Iteration.high_read z η h).1)
  have four := (old.jointly laver_cover).map Iteration.laver_four
  have low := Laver.small_rows.map Iteration.small_split
  have gap := (low.jointly GroupwiseTrees.laver_high).map Iteration.g_gap
  exact ((old.jointly four).jointly low).jointly gap

theoremₛ Iteration.laver_g_prior {M : Structure.{1}}
    (h : M.Models (withSentence laverGroupwisePackage)) : M.Models laverGroupwiseTheory :=
  Iteration.read_joint h fun a => Iteration.read_joint a Iteration.laver_p_prior

theoremₛ laver_groupwise_model : ∃ M : Structure.{1}, M.Models laverGroupwiseTheory := by
  obtain_dep ⟨M,h⟩ := Iteration.laver_g_terminal.model (long_model _ true Laver.ordered)
  exact ⟨M,Iteration.laver_g_prior h⟩

theorem miller_groupwise_concrete : Consistent millerGroupwiseTheory := by
  obtain ⟨_,h⟩ := miller_groupwise_model
  exact FirstOrderSemantics.consistent_l h

theorem laver_groupwise_concrete : Consistent laverGroupwiseTheory := by
  obtain ⟨_,h⟩ := laver_groupwise_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
