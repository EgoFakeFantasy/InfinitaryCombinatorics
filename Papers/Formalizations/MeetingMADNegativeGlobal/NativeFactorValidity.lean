import Formalizations.MeetingMADNegativeGlobal.NativeStageNames
import LaverCone
import LaverProperty

namespace Formalizations.MeetingMADNegativeGlobal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Jensen
open Formalizations.MeetingMADNegativeInner
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

/-- For a countable possibly externally ill-founded ground, truth in
every actual generic through p implies the actual forcing statement.
The regular-negation witness and generic are both genuine. -/
theorem force_from_all_actual_generics {B R p a : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (O : Cond_order_d M B R B) (hp : M.mem p B) (nz : p ≠ B)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (η : Env M n) (hn : ∀ i, Name_d M B (η.bound i))
    (na : Name_d M B a)
    (truth : ∀ G, Generic_d M B R B G → G p →
      ∀ ν : Env (extension_l M zf B R B G) n,
        (∀ i, Qval_d M B R B G (η.bound i) (ν.bound i)) → Formula.satisfies ν φ) :
    Forces_d M B R B φ η p := by
  let η' : Env M n := ⟨η.bound,fun _ => a⟩
  have hn' (t : Term n) : Name_d M B (t.eval η') := by
    cases t with
    | free _ => exact na
    | bound i => exact hn i
  apply (forces_env_l Z.1 φ closed η η' (fun _ => rfl) p).mpr
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨q,hq,neg⟩ := regular_neg_witness_l (forces_regular_l O zf φ η' hn') hp nz no
  obtain_dep ⟨G,gen,gq⟩ := internal_generic_l O enum onto hq.1 hq.2.1
  have gp := gen.upward q p gq hp hq.2.2
  let ν := qenv_l (R:=R) (z:=B) (U:=G) zf η' hn'
  have hv (i : Fin n) : Qval_d M B R B G (η'.bound i) (ν.bound i) :=
    qenv_val_l (R:=R) (z:=B) (U:=G) zf η' hn' (.bound i)
  have negSat := (forcing_closed_truth_l zf O gen (.neg φ)
    (by simpa only [Definitional.Formula.FreeClosed] using closed) η' ν hv).mp
      ⟨q,gq,(forces_neg_l Z.1 φ η' q).mpr neg⟩
  exact (Formula.satisfies_neg_iff ν φ).mp negSat (truth G gen gp ν hv)

namespace StageFactor
variable (θ : UnarySchema 8)


/-- All local object semantics required by the actual iteration.
The proof of this interface will split into rich and genuine fallback
orders. No preservation along a limit is part of this interface. -/
structure Valid : Prop where
  total : Total.{u} θ
  valid : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 6) T A t,
    θ.denote ((η.push T).push A) t →
      Preord_d N A T ∧ Top_d (M := N) A T t ∧
      (∃ w, N.IsOmega w ∧ Proper_d (pairing C) w A T A) ∧
      Separative_d N A T ∧
      (∀ w H k, N.IsOmega w → N.IsPowerSetOf H w →
        N.IsInfiniteCardinal (pairing C) w k →
        N.CardinalLessOrEqual (pairing C) H k → N.CardinalLessOrEqual (pairing C) A k) ∧
      Narrow.LocalCapture N C A T t

variable {g κ om γ S book K W h α δ F L B R b A T t : M.Domain}
include Z in
theorem evaluate_stage (row : Row_stage_d M α B R b) (oa : M.IsOrdinal α) (succ : M.SuccessorOf δ α) (empty : ∀ x, ¬ M.mem x b)
    (raw : StageNames_d pairs θ g κ om γ S book K W h δ F L B R b A T t)
    {G : M.Domain → Prop} (gen : Generic_d M B R B G) :
    let N := extension_l M zf B R B G
    ∃ r cw ck cW ch ca,
      StageInput_d pairs g κ om γ S book α F L b B r ∧
      Check_d M b om cw ∧ Check_d M b K ck ∧ Check_d M b W cW ∧
      Check_d M b h ch ∧ Check_d M b α ca ∧
      ∃ ν : Env N 6, (∀ i, Qval_d M B R B G
        ((env6 B cw ck cW ch ca r).bound i) (ν.bound i)) ∧
      ∃ Q J u, Qval_d M B R B G A Q ∧ Qval_d M B R B G T J ∧ Qval_d M B R B G t u ∧
        θ.denote ((ν.push J).push Q) u := by
  obtain_dep ⟨r,cw,ck,cW,ch,ca,input,wo,ko,Wo,ho,ao,cand⟩ := stage_selected Z θ oa succ raw
  obtain_dep ⟨na,nt,nu,force⟩ := (candidates_iff θ).mp cand
  have nr : Name_d M B r := by
    rcases input with valid | bad
    · obtain ⟨_,_,guess,_,dec⟩ := valid
      exact dec.1
    · exact bad.2.symm ▸ (name_empty_l M (KP.exists_pair kp) B b empty)
  have names : ∀ i, Name_d M B ((env6 B cw ck cW ch ca r).bound i) :=
    Fin.cases nr (Fin.cases (check_name_l M (check_range_l M zf) row.base ao)
      (Fin.cases (check_name_l M (check_range_l M zf) row.base ho)
      (Fin.cases (check_name_l M (check_range_l M zf) row.base Wo)
      (Fin.cases (check_name_l M (check_range_l M zf) row.base ko)
      (Fin.cases (check_name_l M (check_range_l M zf) row.base wo) (fun i => Fin.elim0 i))))))
  let η := env6 B cw ck cW ch ca r
  let η' : Env M 6 := ⟨η.bound,fun _ => r⟩
  have hη (x : Term 6) : Name_d M B (x.eval η') := by
    cases x with
    | free _ => exact nr
    | bound i => exact names i
  let ν := qenv_l (R:=R) (z:=B) (U:=G) zf η' hη
  have hν (i : Fin 6) := qenv_val_l (R:=R) (z:=B) (U:=G) zf η' hη (.bound i)
  obtain_dep ⟨Q,vq⟩ := name_value_l (R:=R) (z:=B) (U:=G) na
  obtain_dep ⟨J,vj⟩ := name_value_l (R:=R) (z:=B) (U:=G) nt
  obtain_dep ⟨u,vu⟩ := name_value_l (R:=R) (z:=B) (U:=G) nu
  have vals : ∀ i, Qval_d M B R B G ((((η.push T).push A).push t).bound i)
      ((((ν.push J).push Q).push u).bound i) := Fin.cases vu (Fin.cases vq (Fin.cases vj hν))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp row.base (row.top p (gen.proper p gp).1)
  have valid := (forcing_closed_truth_l zf row.order gen θ.code.erase θ.code.closed
    (((η.push T).push A).push t) (((ν.push J).push Q).push u) vals).mp
    ⟨b,gb,force b row.base (gen.proper b gb).2⟩
  exact ⟨r,cw,ck,cW,ch,ca,input,wo,ko,Wo,ho,ao,ν,hν,Q,J,u,vq,vj,vu,by simpa only [schema_eval] using valid⟩

#print axioms force_from_all_actual_generics
#print axioms evaluate_stage
end StageFactor
end Formalizations.MeetingMADNegativeGlobal
