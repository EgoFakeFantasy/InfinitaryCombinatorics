import Formalizations.MeetingMADNegativeGlobal.NativeActualSelector

namespace Formalizations.MeetingMADNegativeGlobal.StageFactor
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

variable (rich : BinarySchema 7) in
set_predicate RichRelation_d / richRelation_m (w K W h α r T A t) in M using rich :=
  ⟪binary_pred_anchor_l(rowₛ[T,r,α,h,W,K,w ] , A, t, w)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Fallback_d / fallback_m (A T t) in M using I :=
  ⟪∃ w, Formula.satisfies_isOmega_iff(w) ∧ Laver.condition_sat_l(w,t,t) ∧
    (∀ p, p ∈ A ↔ p ⊆ t ∧ Laver.condition_sat_l(w,t,p)) ∧
    (∀ v ∈ T, ∃ p q, kpair_sat_l(v,p,q)) ∧
    (∀ p q, entry_sat_l(p,q,T) ↔ p ∈ A ∧ q ∈ A ∧ p ⊆ q)⟫

variable (I : kpair_convention_l.Interpretation M) (rich : BinarySchema 7) in
set_predicate Preferred_d / preferred_m (w K W h α r T A t) in M using I,rich :=
  ⟪RichRelation_d(w,K,W,h,α,r,T,A,t) ∨
    ((¬ ∃ T' A' t', RichRelation_d(w,K,W,h,α,r,T',A',t')) ∧ Fallback_d(A,T,t))⟫

noncomputable def preferred (rich : BinarySchema 7) : UnarySchema 8 := {
  code := closedₛ[by exact preferred_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl] preferred_m rich (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

variable (rich : BinarySchema 7)

theorem preferred_read (η : Env M 6) (T A t : M.Domain) :
    (preferred rich).denote ((η.push T).push A) t ↔
      Preferred_d pairs rich (η.bound 5) (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) T A t := by
  simp only [preferred,schema_eval,preferred_sat_l pairs rich Z.1]
  rfl

theorem fallback_iff {A T t : M.Domain} :
    Fallback_d pairs A T t ↔ Formula.satisfies
      ((((Definable.nilEnv t).push T).push A).push t) Laver.formula.code.erase := by
  rw [Laver.formula,TreeFactor.formula_iff Z Laver.test]
  constructor
  · rintro ⟨w,hw,top,law,rel,order⟩
    exact ⟨w,hw,(Laver.read Z w t t).mpr top,
      fun p => (law p).trans (and_congr Iff.rfl (Laver.read Z w t p).symm),rel,order⟩
  · rintro ⟨w,hw,top,law,rel,order⟩
    exact ⟨w,hw,(Laver.read Z w t t).mp top,
      fun p => (law p).trans (and_congr Iff.rfl (Laver.read Z w t p)),rel,order⟩

theorem fallback_exists : ∃ A T t, Fallback_d pairs A T t := by
  obtainₛ w,hw := ⟪ωₛ[M]⟫
  obtain_dep ⟨A,T,t,top,law,rel,order⟩ := TreeFactor.make Z Laver.test Laver.full hw
  exact ⟨A,T,t,w,hw,(Laver.read Z w t t).mp top,
    fun p => (law p).trans (and_congr Iff.rfl (Laver.read Z w t p)),rel,order⟩

/-- The fallback is the actual ordinary Laver poset already proved
proper, separative, real-sized, and Laver in the native library. -/
theorem fallback_valid {A T t : M.Domain} (good : Fallback_d pairs A T t) :
    Preord_d M A T ∧ Top_d (M:=M) A T t ∧
      (∃ w, M.IsOmega w ∧ Proper_d pairs w A T A) ∧
      Separative_d M A T ∧
      (∀ w H k, M.IsOmega w → M.IsPowerSetOf H w →
        M.IsInfiniteCardinal pairs w k → M.CardinalLessOrEqual pairs H k →
        M.CardinalLessOrEqual pairs A k) ∧ Narrow.LocalCapture M Z A T t := by
  let ν := (((Definable.nilEnv t).push T).push A).push t
  have sat := (fallback_iff Z).mp good
  obtain_dep ⟨w,hw,ord⟩ := (TreeFactor.formula_iff Z Laver.test ν).mp sat
  obtain ⟨pre,top⟩ := Laver.ordered.valid M Z ν sat
  have step := Laver.narrow_step M Z ν sat
  refine ⟨pre,top,⟨w,hw,Laver.proper Z hw ord⟩,
    Laver.sepFactor M Z ν sat,Laver.realSized M Z ν sat,step.1,?_⟩
  intro n G hn gen
  have gZ := preserves_zfc_l step.1 Z gen
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gt := gen.upward p t gp top.1 (top.2 p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l step.1 zf gen gt
  exact ⟨gZ,e,chk,all,inj,step.2 n G hn gen gZ e chk all inj⟩

/-- Local rich formula proof obligation, with no totality assumption.
Its inputs are arbitrary actual ZFC models and actual formula values.
The priority wrapper automatically falls back only where no rich
order exists. -/
def RichValid : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) w K W h α r T A t,
    RichRelation_d rich w K W h α r T A t →
    Preord_d N A T ∧ Top_d (M:=N) A T t ∧
      (∃ u, N.IsOmega u ∧ Proper_d (pairing C) u A T A) ∧
      Separative_d N A T ∧
      (∀ w H k, N.IsOmega w → N.IsPowerSetOf H w →
        N.IsInfiniteCardinal (pairing C) w k → N.CardinalLessOrEqual (pairing C) H k →
        N.CardinalLessOrEqual (pairing C) A k) ∧ Narrow.LocalCapture N C A T t

theorem preferred_valid (valid : RichValid.{u} rich) : Valid.{u} (preferred rich) := by
  constructor
  · intro N C η
    classical
    by_cases has : ∃ T A t, RichRelation_d rich (η.bound 5) (η.bound 4) (η.bound 3)
      (η.bound 2) (η.bound 1) (η.bound 0) T A t
    · obtain ⟨T,A,t,good⟩ := has
      exact ⟨T,A,t,(preferred_read C rich η T A t).mpr (.inl good)⟩
    · obtain ⟨A,T,t,fall⟩ := fallback_exists C
      exact ⟨T,A,t,(preferred_read C rich η T A t).mpr (.inr ⟨has,fall⟩)⟩
  · intro N C η T A t sat
    rcases (preferred_read C rich η T A t).mp sat with good | fall
    · exact valid N C _ _ _ _ _ _ T A t good
    · exact fallback_valid C fall.2

include Z in
/-- If the actual stage inputs do have a rich order available, the
selected factor is necessarily rich: the fallback branch is false. -/
theorem preferred_rich_of_available (η : Env M 6) (T A t : M.Domain)
    (sat : (preferred rich).denote ((η.push T).push A) t)
    (has : ∃ T' A' t', RichRelation_d rich (η.bound 5) (η.bound 4) (η.bound 3)
      (η.bound 2) (η.bound 1) (η.bound 0) T' A' t') :
    RichRelation_d rich (η.bound 5) (η.bound 4) (η.bound 3)
      (η.bound 2) (η.bound 1) (η.bound 0) T A t :=
  ((preferred_read Z rich η T A t).mp sat).elim id (fun h => (h.1 has).elim)

#print axioms fallback_exists
#print axioms fallback_valid
#print axioms preferred_valid
#print axioms preferred_rich_of_available
end Formalizations.MeetingMADNegativeGlobal.StageFactor
