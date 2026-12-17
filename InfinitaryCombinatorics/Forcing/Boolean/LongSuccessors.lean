import InfinitaryCombinatorics.Forcing.Boolean.LongValues
import InfinitaryCombinatorics.Forcing.SuccessorValues

/-! Direct applications to long Miller and Mathias systems. The
successor maps, final limit and ground hypotheses remain explicit. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal LongLimit

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate LongDom_d / longDom_m (w k c P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ k ∈ c ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    domAt_sat_l(w,c)⟫

set_predicate MillerValues_d / millerValues_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P)⟫

set_predicate MathiasValues_d / mathiasValues_m () bound in M using I :=
  ⟪∃ w k c P, longDom_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,c) ∧ splitAt_sat_l(w,c)⟫

end

def millerValues : Sentence := ⟨millerValues_m,millerValues_m_freeClosed⟩
def mathiasValues : Sentence := ⟨mathiasValues_m,mathiasValues_m_freeClosed⟩

theorem Point.long_dom (U : Point B) {κ : Cardinal} (big : ℵ₁ < κ)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) κ)
    (cont : LongContinuumValue B κ) :
    ∃ P, LongDom_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName κ.ord)) P := by
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  exact ⟨X,U.omega_name,U.first_of_no_enum cont.1,U.ord_mem (ord_lt_ord.mpr big),hp,
    U.long_continuum (aleph0_lt_aleph_one.trans big) cont hp,U.dom_at d⟩

variable {I : Type} [LinearOrder I] {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
  (h : LongLimit e) (reg : Order.cof I = #I)
  (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠)
  (ch : (𝔠 : Cardinal.{0}) = ℵ₁) (regular : (#I).IsRegular) (big : ℵ₁ < #I)
include h reg proper size ch regular big

open RelativeMiller in
theorem miller_long [Nontrivial B]
    (j : ∀ i, CompleteLatticeHom (Completion (Stage (P i))) B)
    (factor : ∀ i, e i = (j i).comp projection.embed) :
    sentence B millerValues = ⊤ ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert millerValues ZFC) := by
  obtain ⟨d,cont⟩ := h.miller_steps reg proper size ch regular j factor
  have top : sentence B millerValues = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨X,hX⟩ := U.long_dom big d cont
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (millerValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,X,hX⟩
  exact ⟨top,zfc_consistent_insert (top.trans_ne top_ne_bot)⟩

open RelativeMathias in
theorem mathias_long [Nontrivial B]
    (j : ∀ i, CompleteLatticeHom (Completion (Stage (P i))) B)
    (factor : ∀ i, e i = (j i).comp projection.embed) :
    sentence B mathiasValues = ⊤ ∧
    Consistent (YesMetaZFC.SetTheory.Theory.insert mathiasValues ZFC) := by
  obtain ⟨s,b,d,cont⟩ := h.mathias_steps reg proper size ch regular j factor
  have top : sentence B mathiasValues = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨X,hX⟩ := U.long_dom big d cont
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (mathiasValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,X,hX,U.bound_at b,U.split_at s⟩
  exact ⟨top,zfc_consistent_insert (top.trans_ne top_ne_bot)⟩

end InfinitaryCombinatorics.Forcing.Boolean
