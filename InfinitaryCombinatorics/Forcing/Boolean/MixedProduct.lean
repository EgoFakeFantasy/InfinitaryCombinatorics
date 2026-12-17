import InfinitaryCombinatorics.Forcing.Boolean.LongSuccessors
import InfinitaryCombinatorics.Forcing.Boolean.SuccessorWidth
import InfinitaryCombinatorics.Forcing.RandomCohen
import InfinitaryCombinatorics.Forcing.EDValues
import InfinitaryCombinatorics.Forcing.MillerBounding
import InfinitaryCombinatorics.Forcing.ContinuumSuccessor

/-! The mixed random × Cohen product and two single-step applications
outside the ground CH computation. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Mixed_d / mixed_m () bound in M using I :=
  ⟪∃ w k c P h, longDom_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k) ∧ successorWidth_sat_l(w,h) ∧
    (diffBound_sat_l(w,k) ∧ diffDom_sat_l(w,c)) ∧ (locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,c)) ∧
    antiBound_sat_l(w,h,k) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate SingleED_d / singleED_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k)⟫

set_predicate SingleMiller_d / singleMiller_m () bound in M using I :=
  ⟪∃ w k, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ boundAt_sat_l(w,k)⟫
end

def mixedValues : Sentence := ⟨mixed_m,mixed_m_freeClosed⟩
def singleED : Sentence := ⟨singleED_m,singleED_m_freeClosed⟩
def singleMiller : Sentence := ⟨singleMiller_m,singleMiller_m_freeClosed⟩

theorem ccc_continuum_of_dom {κ : Cardinal} (big : ℵ₁ ≤ κ) (cc : ChainCondition ℵ₁ B)
    (cover : BaireCover B κ)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) κ) :
    LongContinuumValue B κ :=
  ⟨fun _ lt _ hv => cc.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr lt) (mk_nat.trans_lt lt) hv,
    fun _ _ le lt _ hv => cc.noCollapse isRegular_aleph_one (big.trans le) lt hv,
    d.distinct,cover⟩

theorem baire_cover_of_count {κ : Cardinal} (cnt : #(ℕ → B) ≤ κ) : BaireCover B κ := by
  have inj : Function.Injective (digits (B := B)) := by
    intro v w e
    funext n m
    simpa [digits] using congrFun e (Nat.pair n m)
  refine ⟨{v | PartitionName v},(mk_set_le _).trans ((mk_le_of_injective inj).trans cnt),
    fun _ h => h,?_⟩
  intro v hv
  refine top_unique (le_iSup_of_le v (le_iSup_of_le hv (le_iInf fun n =>
    le_iInf fun a => le_iInf fun b => le_iInf fun ne => ?_)))
  rw [hv.2 n a b ne,compl_bot]

theorem mixed_at {I : Type} (big : ℵ₁ < #I) (pow : #I ^ ℵ₀ = #I) :
    sentence (RandomCohen.Algebra I I) mixedValues = ⊤ := by
  obtain ⟨b,d⟩ := RandomCohen.baire_values big.le pow
  have cnt := RandomCohen.count (aleph0_lt_aleph_one.trans big).le pow (le_refl #I)
  have cont := ccc_continuum_of_dom big.le (RandomCohen.ccc I I).completion (baire_cover_of_count cnt) d
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hP⟩ := U.long_dom big d cont
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (mixed_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,_,hP,U.bound_at b,U.successor_width,U.difference_at (RandomCohen.ed_values big.le pow),
      U.caught_at (RandomCohen.localization_values big.le pow le_rfl successor_grows),
      U.avoided_at (RandomCohen.anti_values big.le pow successor_positive)⟩

theorem mixed_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert mixedValues ZFC) := by
  let I := (Order.succ (𝔠 : Cardinal.{0})).ord.ToType
  have size : #I = Order.succ 𝔠 := mk_ord_toType _
  have big : ℵ₁ < #I := (aleph_one_le_continuum.trans_lt (Order.lt_succ _)).trans_eq size.symm
  have top := mixed_at big (by rw [size]; exact StemIteration.next_continuum)
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem single_ed_consistent (b : boundingNumber = ℵ₁) (d : dominatingNumber = 𝔠)
    (big : ℵ₁ < (𝔠 : Cardinal.{0})) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert singleED ZFC) := by
  obtain ⟨bb,dd⟩ := EventuallyDifferent.values b d
  have cc := (Stem.sigmaCentered (· ≠ ·)).sigmaLinked.knaster.ccc
  have cont := ccc_continuum_of_dom big.le cc.completion
    (cc.properOnClub.continuum (Stem.size _)).2.2 dd
  have top : sentence (Completion EventuallyDifferent.Poset) singleED = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP⟩ := U.long_dom big dd cont
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (singleED_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,hP,U.bound_at bb⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem single_miller_consistent (b : boundingNumber = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert singleMiller ZFC) := by
  have top : sentence MadMiller.Algebra singleMiller = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (singleMiller_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,U.omega_name,U.first_of_no_enum (fun _ big _ hv => MadMiller.properOnClub.no_collapse hv big),
        U.bound_at (MadMiller.bounding_one b)⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
