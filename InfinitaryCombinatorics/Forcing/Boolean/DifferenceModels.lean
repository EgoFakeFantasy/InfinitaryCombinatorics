import InfinitaryCombinatorics.Forcing.Boolean.SuccessorWidth
import InfinitaryCombinatorics.Forcing.Boolean.Products
import InfinitaryCombinatorics.Forcing.Boolean.StemModels
import InfinitaryCombinatorics.Forcing.Boolean.SingleStep
import InfinitaryCombinatorics.Forcing.RandomLocalization

/-! The eventual difference relation gives opposite gaps in the two
product models. In the ED iteration both minima are the continuum. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal StemIteration

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate CohenDiff_d / cohenDiff_m () bound in M using I :=
  ⟪∃ w k c P h, productBase_sat_l(w,k,c,P) ∧
    boundAt_sat_l(w,k) ∧ domAt_sat_l(w,c) ∧ successorWidth_sat_l(w,h) ∧
    (diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,c)) ∧
    (locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,c)) ∧
    antiBound_sat_l(w,h,k) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate RandomDiff_d / randomDiff_m () bound in M using I :=
  ⟪∃ w k c P b d h, productBase_sat_l(w,k,c,P) ∧ b ∈ c ∧ d ∈ c ∧
    boundAt_sat_l(w,b) ∧ domAt_sat_l(w,d) ∧ successorWidth_sat_l(w,h) ∧
    (diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,k)) ∧
    (locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,c)) ∧
    antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,k)⟫

set_predicate IteratedDiff_d / iteratedDiff_m () bound in M using I :=
  ⟪∃ w k c P h, stemBase_sat_l(w,k,c,P) ∧ successorWidth_sat_l(w,h) ∧
    (diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,c)) ∧
    antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate CHDiff_d / chDiff_m () bound in M using I :=
  ⟪∃ w k P h, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(k,P) ∧
    successorWidth_sat_l(w,h) ∧ (diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,k)) ∧
    (locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,k)) ∧
    antiBound_sat_l(w,h,k) ∧ antiDom_sat_l(w,h,k)⟫
end

def cohenDiff : Sentence := ⟨cohenDiff_m,cohenDiff_m_freeClosed⟩
def randomDiff : Sentence := ⟨randomDiff_m,randomDiff_m_freeClosed⟩
def iteratedDiff : Sentence := ⟨iteratedDiff_m,iteratedDiff_m_freeClosed⟩
def chDiff : Sentence := ⟨chDiff_m,chDiff_m_freeClosed⟩

theorem cohen_difference :
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenDiff ZFC) := by
  obtain ⟨I,size,lt,nt,_,_,_,b,d,s,r⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,
      max_eq_left aleph0_lt_aleph_one.le]
  have cnt := count_sequences (Cohen.size (aleph0_lt_aleph_one.trans lt).le pow) pow
  have top : sentence (Cohen.Algebra I) cohenDiff = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP⟩ := U.product_base lt cnt s r
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (cohenDiff_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,_,hP,U.bound_at b,U.dom_at d,U.successor_width,U.difference_at (Cohen.ed_values lt.le pow),
        U.caught_at (Cohen.localization_values successor_grows lt.le pow),
        U.avoided_at (Cohen.anti_localization_values Nat.succ_pos lt.le pow)⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem random_difference :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomDiff ZFC) := by
  obtain ⟨I,size,lt,nt,_,_,cnt,b,d,s,r⟩ := Random.Product.separation
  have big : ℵ₁ < #I := aleph_one_le_continuum.trans_lt ((cantor _).trans_eq size.symm)
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_le_continuum le_rfl,max_eq_left aleph0_le_continuum]
  have top : sentence (Random.Product.Algebra I) randomDiff = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP,hb,hd,_⟩ := U.random_read big lt cnt b d s r
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (randomDiff_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,_,_,_,hP,U.ord_mem (ord_lt_ord.mpr (Invariants.bounding_le_dominating.trans_lt lt)),
        U.ord_mem (ord_lt_ord.mpr lt),hb,hd,U.successor_width,
        U.difference_at (Random.Product.ed_values big.le pow),
        U.caught_at (Random.Product.localization_values successor_grows big.le pow),
        U.avoided_at (Random.Product.anti_localization_values Nat.succ_pos big.le pow)⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem iterated_difference_at {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), sentence C.Algebra iteratedDiff = ⊤ := by
  obtain ⟨C,c,v,ed,anti⟩ := ed_values reg (aleph0_lt_aleph_one.trans big) pow
  refine ⟨C,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  obtain ⟨P,hP⟩ := stem_base C big pow c v U
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (iteratedDiff_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,_,hP,U.successor_width,U.difference_at ed,U.avoided_at (anti _ successor_positive)⟩

theorem iterated_difference :
    Consistent (YesMetaZFC.SetTheory.Theory.insert iteratedDiff ZFC) := by
  obtain ⟨_,top⟩ := iterated_difference_at (isRegular_succ aleph0_lt_continuum.le)
    (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem proper_difference (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {P : Type} [Preorder P] (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    sentence (Completion P) chDiff = ⊤ := by
  obtain ⟨_,ed,loc,anti⟩ := proper.baire_slalom_ch size ch
  have split := proper.splitting_ch size ch
  have cover : BaireCover (Completion P) ℵ₁ := by
    rw [← ch]
    exact (proper.continuum size).2.2
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := U.continuum_of_le hp (U.power_le_of_cover hp cover) split.1
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (chDiff_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,X,_,U.omega_name,U.first_uncountable split.2.1,hp,cont,
      U.successor_width,U.difference_at ed,U.caught_at (loc _ successor_grows),
      U.avoided_at (anti _ successor_positive)⟩

theorem proper_difference_consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert chDiff ZFC) :=
  zfc_consistent_insert ((proper_difference ch Laver.properOnClub Laver.size).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
