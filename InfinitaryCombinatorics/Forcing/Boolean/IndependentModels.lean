import InfinitaryCombinatorics.Forcing.Boolean.Independent
import InfinitaryCombinatorics.Forcing.Boolean.FamilyModels
import InfinitaryCombinatorics.Forcing.Boolean.FamilySteps

/-! Joint computations of the independent, reaping and ultrafilter
numbers on the same algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal StemIteration
section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate JointIndep_d / jointIndep_m (w c P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isCardinalOf_iff(c,P) ∧ reapingAt_sat_l(w,c) ∧
    ultraAt_sat_l(w,c) ∧ indepAt_sat_l(w,c)⟫

set_predicate LargeIndep_d / largeIndep_m () bound in M using I :=
  ⟪∃ w k c P, firstUncountable_sat_l(w,k) ∧ k ∈ c ∧ jointIndep_sat_l(w,c,P)⟫

end

def largeIndep : Sentence := ⟨largeIndep_m,largeIndep_m_freeClosed⟩

theorem large_indep_top {κ : Cardinal} (big : ℵ₁ < κ) (cnt : #(ℕ → B) ≤ κ)
    (first : ∀ U : Point B, FirstUncountable_d U.pairs (U.proj naturals)
      (U.proj (ordName (ℵ₁ : Cardinal).ord)))
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (u : UltraValue B κ) (i : Independent.IndependenceValue B κ) :
    sentence B largeIndep = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (largeIndep_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,first U,U.ord_mem (ord_lt_ord.mpr big),U.omega_name,hp,U.continuum_at hp cnt r,
      U.reaping_at r,U.ultra_at u,U.indep_at (aleph0_lt_aleph_one.trans big) r i⟩

theorem stem_indep {κ : Cardinal.{0}} {R : ℕ → ℕ → Prop} (C : Presentation κ.ord.ToType R)
    (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) (c : C.ContinuumValue) (v : SharedValues C.Algebra κ) :
    sentence C.Algebra largeIndep = ⊤ := by
  have size := mk_ord_toType κ
  have cnt := (C.subset_count ((aleph0_lt_aleph_one.trans big).trans_eq size.symm).le
    (by rw [size,pow])).trans_eq size
  exact large_indep_top big cnt (fun U => U.first_of_ccc c.1) v.2.1 v.2.2.1 v.2.2.2

theorem large_indep_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert largeIndep ZFC) := by
  obtain ⟨C,c,v,_⟩ := hechler_values (isRegular_succ aleph0_lt_continuum.le)
    (aleph0_lt_continuum.trans (Order.lt_succ _)) next_continuum
  have top := stem_indep C (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum c v
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
