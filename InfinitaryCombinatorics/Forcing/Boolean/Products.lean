import InfinitaryCombinatorics.Forcing.Boolean.Cardinals
import InfinitaryCombinatorics.Forcing.Boolean.JointGaps

/-! Exact internal values for two product extensions. The random
calculation retains the two ground indices separately. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate ProductBase_d / productBase_m (w k c P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    k ∈ c ∧ splitAt_sat_l(w,k) ∧ reapingAt_sat_l(w,c)⟫

set_predicate RandomValues_d / randomValues_m () bound in M using I :=
  ⟪∃ w k c P b d, productBase_sat_l(w,k,c,P) ∧ b ∈ c ∧ d ∈ c ∧
    boundAt_sat_l(w,b) ∧ domAt_sat_l(w,d)⟫

set_predicate CohenValues_d / cohenValues_m () bound in M using I :=
  ⟪∃ w k c P, productBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k) ∧ domAt_sat_l(w,c)⟫

end

def randomValues : Sentence := ⟨randomValues_m,randomValues_m_freeClosed⟩
def cohenValues : Sentence := ⟨cohenValues_m,cohenValues_m_freeClosed⟩

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem product_base (big : ℵ₁ < κ) (cnt : #(ℕ → B) ≤ κ)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) ℵ₁)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    ∃ P, ProductBase_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName κ.ord)) P := by
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  exact ⟨P,U.omega_name,U.first_uncountable s,hp,U.continuum_at hp cnt r,
    U.ord_mem (ord_lt_ord.mpr big),U.split_at s,U.reaping_at r⟩

theorem random_read (big : ℵ₁ < κ) (lt : dominatingNumber < κ) (cnt : #(ℕ → B) ≤ κ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := B)) boundingNumber)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) dominatingNumber)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) ℵ₁)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    ∃ P, ProductBase_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName κ.ord)) P ∧
      BoundAt_d U.pairs (U.proj naturals) (U.proj (ordName boundingNumber.ord)) ∧
      DomAt_d U.pairs (U.proj naturals) (U.proj (ordName dominatingNumber.ord)) ∧
      U.model.SatisfiesSentence randomValues := by
  obtain ⟨P,hP⟩ := U.product_base big cnt s r
  refine ⟨P,hP,U.bound_at b,U.dom_at d,?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (randomValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,_,_,hP,U.ord_mem (ord_lt_ord.mpr (bounding_le_dominating.trans_lt lt)),
      U.ord_mem (ord_lt_ord.mpr lt),U.bound_at b,U.dom_at d⟩

end Point

theorem random_exact :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomValues ZFC) := by
  obtain ⟨I,size,lt,nt,_,_,cnt,b,d,s,r⟩ := Random.Product.separation
  have big : ℵ₁ < #I := aleph_one_le_continuum.trans_lt ((cantor _).trans_eq size.symm)
  have top : sentence (Random.Product.Algebra I) randomValues = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨_,_,_,_,h⟩ := U.random_read big lt cnt b d s r
    exact h
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem cohen_exact :
    Consistent (YesMetaZFC.SetTheory.Theory.insert cohenValues ZFC) := by
  obtain ⟨I,size,lt,nt,_,_,_,b,d,s,r⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,
      max_eq_left aleph0_lt_aleph_one.le]
  have cnt := count_sequences (Cohen.size (aleph0_lt_aleph_one.trans lt).le pow) pow
  have top : sentence (Cohen.Algebra I) cohenValues = ⊤ := by
    refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
    obtain ⟨P,hP⟩ := U.product_base lt cnt s r
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (cohenValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,hP,U.bound_at b,U.dom_at d⟩
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
