import InfinitaryCombinatorics.Forcing.Boolean.Prediction
import InfinitaryCombinatorics.Forcing.Boolean.OmegaModels
import InfinitaryCombinatorics.Forcing.RandomPredictionValues
import InfinitaryCombinatorics.Forcing.CohenPrediction

/-! Read evasion and prediction together with the classical and tail
invariants. In the random product the dominating number stays strictly
below the prediction number. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate PredictBase_d / predictBase_m (w k c P h W) in M using I :=
  ⟪productBase_sat_l(w,k,c,P) ∧ omegaSplitAt_sat_l(w,k) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧ successorWidth_sat_l(w,h) ∧
    (locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,c)) ∧
    wordSet_sat_l(w,W) ∧ evasionAt_sat_l(w,W,k) ∧ predictionAt_sat_l(w,W,c)⟫

set_predicate CohenPredict_d / cohenPredict_m () bound in M using I :=
  ⟪∃ w k c P h W, predictBase_sat_l(w,k,c,P,h,W) ∧ boundAt_sat_l(w,k) ∧ domAt_sat_l(w,c) ∧
    (diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,c)) ∧
    antiBound_sat_l(w,h,k) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate RandomPredict_d / randomPredict_m () bound in M using I :=
  ⟪∃ w k c P h W b d, predictBase_sat_l(w,k,c,P,h,W) ∧ b ∈ c ∧ d ∈ c ∧
    boundAt_sat_l(w,b) ∧ domAt_sat_l(w,d) ∧ (diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,k)) ∧
    antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,k)⟫
end

def cohenPredict : Sentence := ⟨cohenPredict_m,cohenPredict_m_freeClosed⟩
def randomPredict : Sentence := ⟨randomPredict_m,randomPredict_m_freeClosed⟩

theorem cohen_prediction_top {I : Type} (big : ℵ₁ < #I) (pow : #I ^ ℵ₀ = #I) :
    sentence (Cohen.Algebra I) cohenPredict = ⊤ := by
  have b := Cohen.bounding big.le
  have d := Cohen.dominating big.le pow
  have s := Cohen.splitting big.le
  have r := Cohen.reaping big.le pow
  have unc := aleph0_lt_aleph_one.trans big
  have cnt := count_sequences (Cohen.size unc.le pow) pow
  have os := StrongSplitting.omega_splitting (splitter := Cohen.splitter)
    (fun {_} => Cohen.few_unsplit) big.le
  obtain ⟨ev,pr⟩ := Cohen.prediction_values big.le pow
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hP⟩ := U.product_base big cnt s r
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (cohenPredict_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,_,_,⟨hP,U.omega_split_at os,U.ultra_at (Cohen.ultra big.le pow),
      U.indep_at unc r (Cohen.independence big.le pow),U.successor_width,
      U.caught_at (Cohen.localization_values successor_grows big.le pow),U.mem_words,
      U.prediction_at ev pr⟩,U.bound_at b,U.dom_at d,U.difference_at (Cohen.ed_values big.le pow),
      U.avoided_at (Cohen.anti_localization_values Nat.succ_pos big.le pow)⟩

theorem cohen_prediction :
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenPredict ZFC) := by
  obtain ⟨I,size,big,nt,_⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,max_eq_left aleph0_lt_aleph_one.le]
  exact zfc_consistent_insert ((cohen_prediction_top big pow).trans_ne top_ne_bot)

theorem random_prediction_realized :
    ∃ I : Type, Nontrivial (Random.Product.Algebra I) ∧
      sentence (Random.Product.Algebra I) randomPredict = ⊤ := by
  obtain ⟨I,size,lt,nt,_,_,cnt,b,d,ev,pr⟩ := Random.Product.prediction_separation
  have big : ℵ₁ < #I := aleph_one_le_continuum.trans_lt ((cantor _).trans_eq size.symm)
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_le_continuum le_rfl,max_eq_left aleph0_le_continuum]
  have unc := aleph0_lt_aleph_one.trans big
  have s := Random.Product.splitting big.le
  have r := Random.Product.reaping big.le pow
  have os := StrongSplitting.omega_splitting (splitter := Random.Product.splitter)
    (fun {_} => Random.Product.few_unsplit) big.le
  have top : sentence (Random.Product.Algebra I) randomPredict = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP,hb,hd,_⟩ := U.random_read big lt cnt b d s r
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (randomPredict_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,_,_,_,_,⟨hP,U.omega_split_at os,U.ultra_at (Random.Product.ultra big.le pow),
        U.indep_at unc r (Random.Product.independence big.le pow),U.successor_width,
        U.caught_at (Random.Product.localization_values successor_grows big.le pow),U.mem_words,
        U.prediction_at ev pr⟩,U.ord_mem (ord_lt_ord.mpr (bounding_le_dominating.trans_lt lt)),
        U.ord_mem (ord_lt_ord.mpr lt),hb,hd,U.difference_at (Random.Product.ed_values big.le pow),
        U.avoided_at (Random.Product.anti_localization_values Nat.succ_pos big.le pow)⟩
  exact ⟨I,nt,top⟩

theorem random_prediction :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomPredict ZFC) := by
  obtain ⟨_,nt,top⟩ := random_prediction_realized
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
