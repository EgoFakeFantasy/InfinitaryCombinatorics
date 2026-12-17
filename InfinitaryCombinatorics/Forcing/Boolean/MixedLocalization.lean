import InfinitaryCombinatorics.Forcing.Boolean.MixedProduct
import InfinitaryCombinatorics.Forcing.Boolean.LongSlalom

/-! The random coordinates alone give the continuum lower bound.
The Cohen factor may be smaller or even trivial. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate MixedLoc_d / mixedLoc_m () bound in M using I :=
  ⟪∃ w k c P h, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ k ∈ c ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    Formula.satisfies_isFunctionFromTo_iff(h,w,w) ∧ (∀ m ∈ w, growth_sat_l(w,h,m)) ∧
    locBound_sat_l(w,h,k) ∧ locDom_sat_l(w,h,c)⟫
end

def mixedLoc : Sentence := ⟨mixedLoc_m,mixedLoc_m_freeClosed⟩

theorem binary_distinct {x y : ℕ → B}
    (ne : (⨆ n, (x n ⊓ (y n)ᶜ) ⊔ (y n ⊓ (x n)ᶜ)) = ⊤) :
    (⨅ n, relationValue (· = ·) (binaryRows x n) (binaryRows y n)) = ⊥ := by
  refine bot_unique (le_trans ?_ (congrArg (fun z => zᶜ) ne |>.trans compl_top).le)
  rw [compl_iSup]
  refine le_iInf fun n => (iInf_le _ n).trans ?_
  rw [compl_sup]
  refine le_inf ?_ ?_
  · simpa [relationValue,binaryRows] using
      (iInf_le_of_le 0 (iInf_le_of_le 1 (iInf_le _ Nat.zero_ne_one)) :
        relationValue (· = ·) (binaryRows x n) (binaryRows y n) ≤
          (binaryRows x n 0 ⊓ binaryRows y n 1)ᶜ)
  · simpa [relationValue,binaryRows,inf_comm] using
      (iInf_le_of_le 1 (iInf_le_of_le 0 (iInf_le _ Nat.one_ne_zero)) :
        relationValue (· = ·) (binaryRows x n) (binaryRows y n) ≤
          (binaryRows x n 1 ⊓ binaryRows y n 0)ᶜ)

variable {I J : Type} (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I) (small : #J ≤ #I)
include big pow small in
theorem mixed_continuum : LongContinuumValue (RandomCohen.Algebra I J) #I := by
  have cc := (RandomCohen.ccc I J).completion
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #I)
  refine ⟨fun _ lt _ hv => cc.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr lt)
      (mk_nat.trans_lt lt) hv,
    fun _ _ le lt _ hv => cc.noCollapse isRegular_aleph_one (big.trans le) lt hv,
    ⟨fun i => binaryRows (RandomCohen.real J (e i)),fun _ => binary_partition _,?_⟩,
    baire_cover_of_count (RandomCohen.count (aleph0_lt_aleph_one.le.trans big) pow small)⟩
  exact fun _ _ lt => binary_distinct (RandomCohen.distinct J (e.injective.ne lt.ne'))

include pow small in
theorem mixed_loc_top (large : ℵ₁ < #I) {h : ℕ → ℕ} (grow : Localizer.Grows h) :
    sentence (RandomCohen.Algebra I J) mixedLoc = ⊤ := by
  have cont := mixed_continuum large.le pow small
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (mixedLoc_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,X,_,U.omega_name,U.first_of_no_enum cont.1,U.ord_mem (ord_lt_ord.mpr large),hp,
      U.long_continuum (aleph0_lt_aleph_one.trans large) cont hp,
      U.graph_function (check_partition _),U.growth grow,
      U.caught_at (RandomCohen.localization_values large.le pow small grow)⟩

include pow small in
theorem mixed_loc_consistent (large : ℵ₁ < #I) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert mixedLoc ZFC) :=
  zfc_consistent_insert ((mixed_loc_top pow small large successor_grows).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
