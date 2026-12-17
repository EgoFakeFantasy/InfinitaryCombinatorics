import InfinitaryCombinatorics.Forcing.Boolean.InfiniteRows
import InfinitaryCombinatorics.Forcing.Boolean.IndependentModels
import InfinitaryCombinatorics.Forcing.Boolean.DifferenceModels

/-! One real splits an entire internal sequence. The ED coordinate
calculation supplies both small minima without a ground CH assumption. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal StemIteration
section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate BelowOmegaSplit_d / belowOmegaSplit_m (w μ) in M using I :=
  ⟪∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,μ) → (∀ s ∈ A, s ⊆ w) →
    ∃ x, infiniteRows_sat_l(w,x) ∧ ∀ s ∈ A, ¬ cutsRows_sat_l(w,x,s)⟫

set_predicate OmegaSplitAt_d / omegaSplitAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,κ) ∧ (∀ s ∈ A, s ⊆ w) ∧
      ∀ x, infiniteRows_sat_l(w,x) → ∃ s ∈ A, cutsRows_sat_l(w,x,s)) ∧
    ∀ μ ∈ κ, belowOmegaSplit_sat_l(w,μ)⟫

set_predicate CoordinateValues_d / coordinateValues_m () bound in M using I :=
  ⟪∃ w k c P h, stemBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k) ∧ splitAt_sat_l(w,k) ∧
    omegaSplitAt_sat_l(w,k) ∧ ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c) ∧
    successorWidth_sat_l(w,h) ∧ (diffBound_sat_l(w,c) ∧ diffDom_sat_l(w,c)) ∧
    antiBound_sat_l(w,h,c) ∧ antiDom_sat_l(w,h,c)⟫

set_predicate OmegaGap_d / omegaGap_m () bound in M using I :=
  ⟪∃ w k c P, productBase_sat_l(w,k,c,P) ∧ omegaSplitAt_sat_l(w,k) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c)⟫

set_predicate OmegaCH_d / omegaCH_m () bound in M using I :=
  ⟪∃ w c P, firstUncountable_sat_l(w,c) ∧ jointIndep_sat_l(w,c,P) ∧
    adAt_sat_l(w,c) ∧ splitAt_sat_l(w,c) ∧ omegaSplitAt_sat_l(w,c)⟫
end

def coordinateValues : Sentence := ⟨coordinateValues_m,coordinateValues_m_freeClosed⟩
def omegaGap : Sentence := ⟨omegaGap_m,omegaGap_m_freeClosed⟩
def omegaCH : Sentence := ⟨omegaCH_m,omegaCH_m_freeClosed⟩

theorem Point.omega_split_at (U : Point B) {κ : Cardinal}
    (h : DominatingValue (fun v : ℕ → ℕ → B => ∀ n, InfiniteName (v n)) (fun _ => True)
      (fun v s => ⨅ n, splits (v n) s) κ) :
    OmegaSplitAt_d U.pairs (U.proj naturals) (U.proj (ordName κ.ord)) := by
  apply omegaSplitCode.minimum U h (p := fun a =>
    value (args naturals a) (belowOmegaSplit_m (.bound 0) (.bound 1)))
  intro a V
  rw [← V.truth,belowOmegaSplit_sat_l V.pairs V.extensional]
  rfl

theorem ed_coordinates_at {κ : Cardinal.{0}} (reg : κ.IsRegular)
    (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), sentence C.Algebra coordinateValues = ⊤ ∧
      sentence C.Algebra edGap = ⊤ := by
  have unc := aleph0_lt_aleph_one.trans big
  obtain ⟨C,c,b,s,os,v,d,a⟩ := ed_coordinate_values reg unc pow
  refine ⟨C,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_),
    top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  · obtain ⟨P,hP⟩ := stem_base C big pow c v U
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (coordinateValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,_,hP,U.bound_at b,U.split_at s,U.omega_split_at os,U.ultra_at v.2.2.1,
        U.indep_at unc v.2.1 v.2.2.2,U.successor_width,U.difference_at d,
        U.avoided_at (a _ successor_positive)⟩
  · obtain ⟨P,hP⟩ := stem_base C big pow c v U
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (edGap_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,hP,U.bound_at b⟩

theorem ed_coordinates :
    Consistent (YesMetaZFC.SetTheory.Theory.insert coordinateValues ZFC) ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert edGap ZFC) := by
  obtain ⟨_,joint,gap⟩ := ed_coordinates_at (isRegular_succ aleph0_lt_continuum.le)
    (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum
  exact ⟨zfc_consistent_insert (joint.trans_ne top_ne_bot),zfc_consistent_insert (gap.trans_ne top_ne_bot)⟩

end InfinitaryCombinatorics.Forcing.Boolean
