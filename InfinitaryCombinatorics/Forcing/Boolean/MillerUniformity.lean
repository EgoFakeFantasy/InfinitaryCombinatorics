import InfinitaryCombinatorics.Forcing.Boolean.TreeCategory
import CategoryUniformity

/-! The four category characteristics and both difference numbers in the Miller model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate MillerFour_d / millerFour_m () bound in M using I :=
  ⟪∃ w k c P S N, baseValues_sat_l(w,k,c,P) ∧ spectrum_sat_l(w,S,N,k,k,k,c) ∧
    diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,k) ∧ antiAll_sat_l(w,k)⟫

def millerFour : Sentence := ⟨millerFour_m,millerFour_m_freeClosed⟩
def millerFourTheory := YesMetaZFC.SetTheory.Theory.insert millerFour millerCategoryTheory

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

theoremₛ small_difference {w k} (hw : M.IsOmega w) (hk : M.IsHartogsNumber pairs k w)
    (η : Env M 0) (sat : Formula.satisfies η nonOne.formula) :
    DiffBound_d pairs w k := by
  obtain_dep ⟨x,j,_,_,hx,hj,space,non⟩ := (nonOne_sat_l pairs Z.1 η).mp sat
  obtain ⟨eq,eq'⟩ := WeakBounding.same_first Z hw hk hx hj
  subst x j
  exact (difference_iff Z hw space k).1.mp non

/-- Read the old nonmeager witness and the reaping bound on the same
copy of ω. The full category spectrum uses one Baire space. -/
theoremₛ miller_four (η : Env M 0)
    (sat : Formula.satisfies η (joint millerDense nonOne).formula) :
    Formula.satisfies η millerFour.formula := by
  obtain ⟨old,small⟩ := (joint_iff η millerDense nonOne).mp sat
  obtain_dep ⟨w,k,c,P,hd,next,four,_⟩ := (millerDense_sat_l pairs Z.1 η).mp old
  have base := to_base Z hd next
  obtain ⟨hw,one,_,py,card,d⟩ := hd
  obtain ⟨⟨S,N,space,ad,cv⟩,dd,_⟩ := low_cover Z hw py card one four.1 (.inr four.2.2.1)
  have db := small_difference Z hw base.2.1 η small
  have hn := (difference_iff Z hw space k).1.mpr db
  exact (millerFour_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,base,
    ⟨space,ad,cv,hn,cof_continuum Z hw space py card (read_dom Z hw d)⟩,db,dd,anti_all Z hw db dd⟩

omit Z in
theoremₛ miller_prior (h : M.Models (withSentence millerJoint)) :
    M.Models millerCategoryTheory := by
  have old : M.Models millerDenseTheory := strengthen (extend h miller_read) miller_dense
  exact add_sentence (σ := millerDense) old (fun _ hs => .inr (.inr (.inr (.inl hs))))
    (.inl rfl) miller_category

end Iteration

def buildMillerFour := properResult Miller.formula (joint (joint millerDense nonOne) millerFour)

theoremₛ derives_buildMillerFour : Derives ZFC buildMillerFour :=
  derives_proper_result _ _ Miller.presentation.projections
    (Iteration.augment (Iteration.miller_lower_result.jointly miller_uniformity) Iteration.miller_four)

theoremₛ miller_four_model : ∃ M : Structure.{1}, M.Models millerFourTheory := by
  have old : Result.{1} Miller.formula millerDense true :=
    Iteration.miller_result.map (fun z η sat =>
      Iteration.miller_dense z η (Iteration.miller_read z η sat).1)
  exact Iteration.extend_result Iteration.miller_result
    ((old.jointly miller_uniformity).map Iteration.miller_four)
    Iteration.miller_prior Miller.ordered

theorem miller_four_concrete : Consistent millerFourTheory := by
  obtain ⟨_,h⟩ := miller_four_model
  exact FirstOrderSemantics.consistent_l h

end InfinitaryCombinatorics.Forcing.Boolean
