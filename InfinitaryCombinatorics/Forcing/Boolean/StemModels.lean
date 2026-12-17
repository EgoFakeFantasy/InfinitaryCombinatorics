import InfinitaryCombinatorics.Forcing.Boolean.Noncollapse
import InfinitaryCombinatorics.Forcing.ContinuumSuccessor
import InfinitaryCombinatorics.Forcing.EDSeparation

/-! The finite support Hechler and eventually different presentations.
The small bounding number in the ED extension uses a separate ground
hypothesis. The common values and the Hechler calculation do not. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Invariants StemIteration

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate StemBase_d / stemBase_m (w k c P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P) ∧
    k ∈ c ∧ domAt_sat_l(w,c) ∧ reapingAt_sat_l(w,c)⟫

set_predicate HechlerValues_d / hechlerValues_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,c)⟫

set_predicate EDValues_d / edValues_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P)⟫

set_predicate EDGap_d / edGap_m () bound in M using I :=
  ⟪∃ w k c P, stemBase_sat_l(w,k,c,P) ∧ boundAt_sat_l(w,k)⟫

end

def hechlerValues : Sentence := ⟨hechlerValues_m,hechlerValues_m_freeClosed⟩
def edValues : Sentence := ⟨edValues_m,edValues_m_freeClosed⟩
def edGap : Sentence := ⟨edGap_m,edGap_m_freeClosed⟩

variable {κ : Cardinal.{0}} {R : ℕ → ℕ → Prop}

theorem stem_base (C : Presentation κ.ord.ToType R) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ)
    (c : C.ContinuumValue) (v : SharedValues C.Algebra κ) (U : Point C.Algebra) :
    ∃ P, StemBase_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord))
      (U.proj (ordName κ.ord)) P := by
  have size := mk_ord_toType κ
  have cnt := (C.subset_count ((aleph0_lt_aleph_one.trans big).trans_eq size.symm).le
    (by rw [size,pow])).trans_eq size
  obtain ⟨P,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  exact ⟨P,U.omega_name,U.first_of_ccc c.1,hp,U.continuum_at hp cnt v.2.1,
    U.ord_mem (ord_lt_ord.mpr big),U.dom_at v.1,U.reaping_at v.2.1⟩

theorem hechler_at (reg : κ.IsRegular) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≤ ·), sentence C.Algebra hechlerValues = ⊤ := by
  obtain ⟨C,c,v,b,_⟩ := hechler_values reg (aleph0_lt_aleph_one.trans big) pow
  refine ⟨C,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  obtain ⟨P,hP⟩ := stem_base C big pow c v U
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (hechlerValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,hP,U.bound_at b⟩

theorem ed_at (reg : κ.IsRegular) (big : ℵ₁ < κ) (pow : κ ^ ℵ₀ = κ) :
    ∃ C : Presentation κ.ord.ToType (· ≠ ·), sentence C.Algebra edValues = ⊤ ∧
      (boundingNumber = ℵ₁ → sentence C.Algebra edGap = ⊤) := by
  obtain ⟨C,c,v,_,_⟩ := ed_values reg (aleph0_lt_aleph_one.trans big) pow
  refine ⟨C,top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_),
    fun ground => top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)⟩
  · obtain ⟨P,hP⟩ := stem_base C big pow c v U
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (edValues_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,hP⟩
  · obtain ⟨P,hP⟩ := stem_base C big pow c v U
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (edGap_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
      ⟨_,_,_,P,hP,U.bound_at (C.small_b ground)⟩

theorem hechler_exact :
    Consistent (YesMetaZFC.SetTheory.Theory.insert hechlerValues ZFC) := by
  obtain ⟨C,top⟩ := hechler_at (isRegular_succ aleph0_lt_continuum.le)
    (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum
  exact zfc_consistent_insert (top.trans_ne top_ne_bot)

theorem ed_exact :
    Consistent (YesMetaZFC.SetTheory.Theory.insert edValues ZFC) ∧
    (boundingNumber = ℵ₁ → Consistent (YesMetaZFC.SetTheory.Theory.insert edGap ZFC)) := by
  obtain ⟨C,top,more⟩ := ed_at (isRegular_succ aleph0_lt_continuum.le)
    (aleph_one_le_continuum.trans_lt (Order.lt_succ _)) next_continuum
  exact ⟨zfc_consistent_insert (top.trans_ne top_ne_bot),
    fun h => zfc_consistent_insert ((more h).trans_ne top_ne_bot)⟩

end InfinitaryCombinatorics.Forcing.Boolean
