import InfinitaryCombinatorics.Forcing.Boolean.MixedProduct

/-! Closed comparisons of successive entries in ℵ₁ ≤ 𝔟 ≤ 𝔡 ≤ 𝔠.
The host chooses syntax only. The strict cases use internal ordinal
membership. In an equality case the two minima share one witness. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate HighB_d / highB_m () bound in M using I :=
  ⟪∃ w k b, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    k ∈ b ∧ boundAt_sat_l(w,b)⟫

set_predicate StrictBD_d / strictBD_m () bound in M using I :=
  ⟪∃ w b d, Formula.satisfies_isOmega_iff(w) ∧ boundAt_sat_l(w,b) ∧
    domAt_sat_l(w,d) ∧ b ∈ d⟫

set_predicate EqualBD_d / equalBD_m () bound in M using I :=
  ⟪∃ w b, Formula.satisfies_isOmega_iff(w) ∧ boundAt_sat_l(w,b) ∧ domAt_sat_l(w,b)⟫

set_predicate StrictDC_d / strictDC_m () bound in M using I :=
  ⟪∃ w P d c, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    domAt_sat_l(w,d) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧ d ∈ c⟫

set_predicate EqualDC_d / equalDC_m () bound in M using I :=
  ⟪∃ w P d, Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    domAt_sat_l(w,d) ∧ Formula.satisfies_isCardinalOf_iff(d,P)⟫
end

open scoped Classical in
def compareB (β : Cardinal) : Sentence :=
  if ℵ₁ < β then ⟨highB_m, highB_m_freeClosed⟩ else singleMiller

open scoped Classical in
def compareBD (β δ : Cardinal) : Sentence :=
  if β < δ then ⟨strictBD_m, strictBD_m_freeClosed⟩ else ⟨equalBD_m, equalBD_m_freeClosed⟩

open scoped Classical in
def compareDC (δ κ : Cardinal) : Sentence :=
  if δ < κ then ⟨strictDC_m, strictDC_m_freeClosed⟩ else ⟨equalDC_m, equalDC_m_freeClosed⟩

variable {β δ κ : Cardinal.{0}}

theorem compareB_top (le : ℵ₁ ≤ β) (cc : ChainCondition ℵ₁ B)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) β) :
    sentence B (compareB β) = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  rw [Structure.satisfiesSentence_iff]
  intro f
  unfold compareB
  split
  · rename_i lt
    exact (highB_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,U.omega_name,U.first_of_ccc cc,U.ord_mem (ord_lt_ord.mpr lt),U.bound_at b⟩
  · rename_i nlt
    rw [← le.antisymm (le_of_not_gt nlt)] at b
    exact (singleMiller_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,U.omega_name,U.first_of_ccc cc,U.bound_at b⟩

theorem compareBD_top (le : β ≤ δ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) β)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) δ) :
    sentence B (compareBD β δ) = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  rw [Structure.satisfiesSentence_iff]
  intro f
  unfold compareBD
  split
  · rename_i lt
    exact (strictBD_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,U.omega_name,U.bound_at b,U.dom_at d,U.ord_mem (ord_lt_ord.mpr lt)⟩
  · rename_i nlt
    rw [le.antisymm (le_of_not_gt nlt)] at b
    exact (equalBD_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,U.omega_name,U.bound_at b,U.dom_at d⟩

theorem compareDC_top (le : δ ≤ κ) (big : ℵ₀ < κ)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) δ)
    (cont : LongContinuumValue B κ) :
    sentence B (compareDC δ κ) = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  rw [Structure.satisfiesSentence_iff]
  intro f
  unfold compareDC
  split
  · rename_i lt
    exact (strictDC_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,P,_,_,U.omega_name,hp,U.dom_at d,U.long_continuum big cont hp,U.ord_mem (ord_lt_ord.mpr lt)⟩
  · rename_i nlt
    rw [le.antisymm (le_of_not_gt nlt)] at d
    exact (equalDC_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,P,_,U.omega_name,hp,U.dom_at d,U.long_continuum big cont hp⟩

end InfinitaryCombinatorics.Forcing.Boolean
