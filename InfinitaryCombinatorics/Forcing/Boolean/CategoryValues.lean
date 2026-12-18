import InfinitaryCombinatorics.Forcing.Boolean.CategoryTransfer

/-! Reading off the new values in the original terminal structures. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

open BaireCategory Definable

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate PerfectLower_d / perfectLower_m () bound in M using I :=
  ⟪∃ w k c P, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ lowCover_sat_l(w,k) ∧ lowLocalization_sat_l(w,k)⟫

set_predicate MillerCategory_d / millerCategory_m () bound in M using I :=
  ⟪∃ w k c P S N, baseValues_sat_l(w,k,c,P) ∧ lowCover_sat_l(w,k) ∧ lowLocalization_sat_l(w,k) ∧
    highLocalization_sat_l(w,c) ∧ space_sat_l(w,S,N) ∧ cof_sat_l(w,S,N,c)⟫

set_predicate DominatingUpper_d / dominatingUpper_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ highNon_sat_l(w,c) ∧ highLocalization_sat_l(w,c)⟫

set_predicate MixedLocal_d / mixedLocal_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ lowLocalization_sat_l(w,k) ∧ highLocalization_sat_l(w,c)⟫

set_predicate HechlerWidths_d / hechlerWidths_m () bound in M using I :=
  ⟪∃ w k c P, baseValues_sat_l(w,k,c,P) ∧ highLocalization_sat_l(w,c) ∧
    diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,c) ∧ antiAll_sat_l(w,c)⟫

end

def perfectLower : Sentence := ⟨perfectLower_m,perfectLower_m_freeClosed⟩
def millerCategory : Sentence := ⟨millerCategory_m,millerCategory_m_freeClosed⟩
def dominatingUpper : Sentence := ⟨dominatingUpper_m,dominatingUpper_m_freeClosed⟩
def mixedLocal : Sentence := ⟨mixedLocal_m,mixedLocal_m_freeClosed⟩
def hechlerWidths : Sentence := ⟨hechlerWidths_m,hechlerWidths_m_freeClosed⟩

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC)
local_alias "pairs" => pairing Z
include Z

theoremₛ perfect_lower (η : Env M 0) (sat : Formula.satisfies η perfectDense.formula) :
    Formula.satisfies η perfectLower.formula := by
  obtain_dep ⟨w,k,c,P,hw,one,next,py,card,b,d,_⟩ := (perfectDense_sat_l pairs Z.1 η).mp sat
  exact (perfectLower_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,hw,one,next,py,card,
    low_cover Z hw py card one b (.inl d),low_localization Z hw one b⟩

theoremₛ miller_category (η : Env M 0) (sat : Formula.satisfies η millerDense.formula) :
    Formula.satisfies η millerCategory.formula := by
  obtain_dep ⟨w,k,c,P,hd,next,four,_⟩ := (millerDense_sat_l pairs Z.1 η).mp sat
  have ⟨hw,one,_,py,card,d⟩ := hd
  obtain_dep ⟨S,N,space⟩ := universe_exists Z hw
  exact (millerCategory_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,S,N,to_base Z hd next,
    low_cover Z hw py card one four.1 (.inr four.2.2.1),low_localization Z hw one four.1,
    high_localization Z hw py card four.1 d,space,cof_continuum Z hw space py card (read_dom Z hw d)⟩

theoremₛ dominating_upper {w k c P} (η : Env M 0)
    (hd : LongDom_d pairs w k c P) (next : NextCard_d pairs k c) (bn : BoundAt_d pairs w c) :
    Formula.satisfies η dominatingUpper.formula := by
  have ⟨hw,_,_,py,card,d⟩ := hd
  exact (dominatingUpper_sat_l pairs Z.1 η).mpr
    ⟨w,k,c,P,to_base Z hd next,high_non Z hw py card bn,high_localization Z hw py card bn d⟩

theoremₛ large_upper (η : Env M 0) (sat : Formula.satisfies η largeTwo.formula) :
    Formula.satisfies η dominatingUpper.formula := by
  obtain_dep ⟨_,_,_,_,hd,next,b,_⟩ := (largeTwo_sat_l pairs Z.1 η).mp sat
  exact dominating_upper Z η hd next b

theoremₛ mathias_upper (η : Env M 0) (sat : Formula.satisfies η mathiasTwo.formula) :
    Formula.satisfies η dominatingUpper.formula := by
  obtain_dep ⟨_,_,_,_,hd,next,four,_⟩ := (mathiasTwo_sat_l pairs Z.1 η).mp sat
  exact dominating_upper Z η hd next four.1

theoremₛ mixed_local (η : Env M 0) (sat : Formula.satisfies η Stem.tightModel.formula) :
    Formula.satisfies η mixedLocal.formula := by
  obtain_dep ⟨w,k,c,P,base,_,_,_,_,b,d,_⟩ := (Stem.tightModel_sat_l pairs Z.1 η).mp sat
  have ub := bound_at Z base.1 b
  exact (mixedLocal_sat_l pairs Z.1 η).mpr ⟨w,k,c,P,base,
    low_localization Z base.1 (read_cardinals Z base).1 ub,
    high_localization Z base.1 base.2.2.2.1 base.2.2.2.2 ub (dom_at Z base.1 d)⟩

theoremₛ hechler_widths (η : Env M 0)
    (sat : Formula.satisfies η (joint largeTwo allLarge).formula) :
    Formula.satisfies η hechlerWidths.formula := by
  obtain ⟨left,right⟩ := (joint_iff η largeTwo allLarge).mp sat
  obtain_dep ⟨w,k,c,P,hd,next,b,_⟩ := (largeTwo_sat_l pairs Z.1 η).mp left
  obtain_dep ⟨x,j,l,Q,S,N,base,space,_,cv,hn,_⟩ := (allLarge_sat_l pairs Z.1 η).mp right
  have old := to_base Z hd next
  obtain ⟨ex,ej,el,eq⟩ := align_base Z old base
  subst x j l Q
  obtain ⟨db,dd,_⟩ := difference_values Z hd.1 space hn cv
  have ⟨hw,_,_,py,card,d⟩ := hd
  exact (hechlerWidths_sat_l pairs Z.1 η).mpr
    ⟨w,k,c,P,old,high_localization Z hw py card b d,db,dd,anti_all Z hw db dd⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
