import InfinitaryCombinatorics.Forcing.Boolean.MAD
import InfinitaryCombinatorics.Forcing.Boolean.Products
import InfinitaryCombinatorics.Forcing.Boolean.StemModels
import InfinitaryCombinatorics.Forcing.CohenMad
import InfinitaryCombinatorics.Forcing.MdIteration

/-! Joint values, in each case on one fixed completion. The Cohen and
ED arguments both use ground CH, with different MAD preservation theorems.
The random product here has ground continuum many coordinates. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants StemIteration
section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate LargeFamilies_d / largeFamilies_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,c) ∧
    ultraAt_sat_l(w,c) ∧ adAt_sat_l(w,c)⟫

set_predicate SmallFamilies_d / smallFamilies_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k) ∧
    splitAt_sat_l(w,k) ∧ ultraAt_sat_l(w,c) ∧ adAt_sat_l(w,k)⟫

set_predicate RandomFamilies_d / randomFamilies_m () bound in M using I :=
  ⟪∃ w k c P, productBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,c) ∧
    domAt_sat_l(w,c) ∧ ultraAt_sat_l(w,c) ∧ adAt_sat_l(w,c)⟫
end

def largeFamilies : Sentence := ⟨largeFamilies_m,largeFamilies_m_freeClosed⟩
def smallFamilies : Sentence := ⟨smallFamilies_m,smallFamilies_m_freeClosed⟩
def randomFamilies : Sentence := ⟨randomFamilies_m,randomFamilies_m_freeClosed⟩

theorem large_families_top {κ : Cardinal.{0}} (C : Presentation κ.ord.ToType (· ≤ ·))
    (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) (c : C.ContinuumValue) (v : SharedValues C.Algebra κ)
    (b : BoundingValue PartitionName PartitionName (leStar (B := C.Algebra)) κ)
    (mad : MADValue C.Algebra κ) : sentence C.Algebra largeFamilies = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hP⟩ := stem_base C big pow c v U
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (largeFamilies_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,hP,U.bound_at b,U.ultra_at v.2.2.1,U.ad_at mad⟩

theorem hechler_families {κ : Cardinal.{0}} (reg : κ.IsRegular) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≤ ·), sentence C.Algebra largeFamilies = ⊤ := by
  obtain ⟨C,c,v,b,mad⟩ := hechler_values reg (aleph0_lt_aleph_one.trans big) pow
  exact ⟨C,large_families_top C big pow c v b mad⟩

theorem hechler_families_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert largeFamilies ZFC) := by
  obtain ⟨C,top⟩ := hechler_families (isRegular_succ aleph0_lt_continuum.le)
    (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem ed_families (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ C : Presentation (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType (· ≠ ·),
      sentence C.Algebra smallFamilies = ⊤ := by
  obtain ⟨_,_,_,_,C,kept,c,b,s,_,v,_⟩ := ed_aleph_two_mad ch
  refine ⟨C,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  obtain ⟨P,hP⟩ := stem_base C (Order.lt_succ _) (by rw [← ch]; exact next_continuum) c v U
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (smallFamilies_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,hP,U.bound_at b,U.split_at s,U.ultra_at v.2.2.1,U.ad_at kept.2.2⟩

theorem cohen_families_top {I : Type} (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (lt : ℵ₁ < #I) (pow : #I ^ ℵ₀ = #I) :
    sentence (Cohen.Algebra I) smallFamilies = ⊤ := by
  have b := Cohen.bounding lt.le
  have d := Cohen.dominating lt.le pow
  have s := Cohen.splitting lt.le
  have r := Cohen.reaping lt.le pow
  have cnt := count_sequences (Cohen.size (aleph0_lt_aleph_one.trans lt).le pow) pow
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hw,hk,hp,hc,big,hs,hr⟩ := U.product_base lt cnt s r
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (smallFamilies_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,⟨hw,hk,hp,hc,big,U.dom_at d,hr⟩,U.bound_at b,hs,
      U.ultra_at (Cohen.ultra lt.le pow),U.ad_at (Cohen.mad I ch)⟩

theorem cohen_families (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ I : Type, Nontrivial (Cohen.Algebra I) ∧ sentence (Cohen.Algebra I) smallFamilies = ⊤ := by
  obtain ⟨I,size,lt,nt,_⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,
      max_eq_left aleph0_lt_aleph_one.le]
  exact ⟨I,nt,cohen_families_top ch lt pow⟩

theorem small_families_consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert smallFamilies ZFC) := by
  obtain ⟨C,top⟩ := ed_families ch
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem random_families (bc : boundingNumber = 𝔠) (large : ℵ₁ < (𝔠 : Cardinal.{0})) :
    ∃ I : Type, Nontrivial (Random.Product.Algebra I) ∧
      sentence (Random.Product.Algebra I) randomFamilies = ⊤ := by
  obtain ⟨I,size,lt,nt,_,_,cnt,s,b,mad⟩ := Random.Product.mad_separation bc large
  have pow : #I ^ ℵ₀ = #I := by rw [size,continuum_power_aleph0]
  have d := (Random.values (Random.Product.prob I)).2.2
  have dc := dominating_le_continuum.antisymm (bc ▸ bounding_le_dominating)
  rw [dc,← size] at d
  refine ⟨I,nt,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  obtain ⟨P,hP⟩ := U.product_base lt cnt s (Random.Product.reaping lt.le pow)
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (randomFamilies_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,hP,U.bound_at b,U.dom_at d,U.ultra_at (Random.Product.ultra lt.le pow),U.ad_at mad⟩

theorem random_families_consistent (bc : boundingNumber = 𝔠) (large : ℵ₁ < (𝔠 : Cardinal.{0})) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert randomFamilies ZFC) := by
  obtain ⟨_,_,top⟩ := random_families bc large
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
