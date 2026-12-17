import BoundPreparation
import BaseRefine

/-! Extra invariant for the YesMetaZFC proper-iteration thread. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Bounding

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω W b

open YesMetaZFC.SetTheory.Internal
variable {l t G P χ I J : M.Domain}

/- The extra invariant is a forced membership in an old set of
conditions. The set may depend on h and need not belong to N. -/
variable (M : Structure.{u}) in
set_predicate State_d / state_m (ω B R b D V H W N h p y) in M :=
  ⟪∃ s τ X η, kpair_sat_l(y,s,τ) ∧
    (∀ q ∈ X, entry_sat_l(q,p,V) ∧ guard_sat_l(ω,B,D,V,H,W,N,h,q)) ∧
    check_sat_l(b,X,η) ∧ mem_force_sat_l(B,R,B,s,τ,η)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Thread_d / thread_m (F K b D V N A ω W H h p i y) in M using I :=
  ⟪∃ α B R, entry_sat_l(i,α,A) ∧ entry_sat_l(α,B,F) ∧ entry_sat_l(α,R,K) ∧
    row_pr_state_sat_l(α,B,R,b,D,N,y) ∧ state_sat_l(ω,B,R,b,D,V,H,W,N,h,p,y)⟫

noncomputable def invariant : BinarySchema (5+8) := {
  code := closedₛ thread_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 1) .newest }

noncomputable def parameters (ω W H h p : M.Domain) : Env M 5 :=
  (((((Definable.nilEnv p).push p).push h).push H).push W).push ω

theorem invariant_law (F K b D V N A E ω W H h p i y : M.Domain) :
    invariant.denote (requestEnv (parameters ω W H h p) F K b D V N A E) i y ↔
      Thread_d pairs F K b D V N A ω W H h p i y := by
  let η := ((requestEnv (parameters ω W H h p) F K b D V N A E).push i).push y
  unfold invariant
  simp only [schema_eval]
  exact thread_sat_l pairs Z.1 η
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 1) .newest

theoremₛ start (row : Row_stage_d M α B R b) (qp : Entry_d M q p V)
    (guard : Guard_d M ω B D V H W N h q)
    (code : KPair_d M y m τ) (check : Check_d M b q τ)
    (state : Row_pr_state_d pairs α B R b D N y) :
    State_d M ω B R b D V H W N h p y := by
  obtain_dep ⟨s,σ,_,key,master,_⟩ := state
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  obtain_dep ⟨X,unit⟩ := KP.exists_singleton kp q
  obtain_dep ⟨η,ce,_⟩ := zf_check_l M zf row.base X
  refine ⟨m,τ,X,η,code,?_,ce,
    check_mem_force_l row.order zf row.base check ce master.1 (row.top m master.1) ((unit q).mpr rfl)⟩
  intro r hr
  have eq := (unit r).mp hr
  subst r
  exact ⟨qp,guard⟩

theoremₛ advance (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (hp : M.mem p D) (pil : Row_pil_d pairs α B R b C S N)
    (task : ∀ r, M.mem r E ↔ M.mem r D ∧ Initial_d M V H p h k r)
    (moves : ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
      ∀ q, M.mem q N → Active M B D V U q → Guard_d M ω B D V H W N h q →
      ∃ r, M.mem r N ∧ Active M B D V U r ∧
        Entry_d M r q V ∧ Hit_d M H k r h ∧ Guard_d M ω C D V H W N h r)
    (state : Row_pr_state_d pairs α B R b D N y) (extra : State_d M ω B R b D V H W N h p y) :
    ∃ z, Row_pr_state_d pairs β C S b D N z ∧ State_d M ω C S b D V H W N h p z ∧
      Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m,τ,Q,code,master,name,quot,hit⟩ := state
  obtain_dep ⟨m',τ',X,η,key,sub,check,forced⟩ := extra
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  obtainₛ Y,cut := ⟪r ∈ E | guard_sat_l(ω,C,D,V,H,W,N,h,r)⟫
  obtain_dep ⟨z,s,σ,a,st,move,pair,_,ca,member⟩ :=
    advance_quotient Z enum onto hull bn ab row next.order O first last code master quot name hit
      (E := Y) (by
        rintro U gen gm q qn active ⟨e,chk,all,inj,val⟩
        have qx := (image_member_l e inj all).mp
          ((qval_mem_forcing_l row.order zf gen val (chk X η check)).mp ⟨m,gm,forced⟩)
        obtain ⟨qp,guard⟩ := sub q qx
        obtain_dep ⟨r,rn,hr,rq,good,ready⟩ := moves m master U gen gm q qn active guard
        exact ⟨r,rn,hr,rq,(cut r).mpr ⟨(task r).mpr
          ⟨hr.1,O.trans r q p hr.1 active.1 hp rq qp,good⟩,ready⟩⟩)
      (fun _ => True) (by
        intro ρ Q' q' n' h'
        obtain_dep ⟨s,sc,ms,master',low⟩ := pil ρ m Q' q' n' h' master
        exact ⟨s,sc,ms,master',low,trivial⟩)
  refine ⟨z,st,⟨s,σ,Y,a,pair,?_,ca,member⟩,
    move_subset Z row.base (fun r hr => ((cut r).mp hr).1) move⟩
  intro r hr
  obtain ⟨re,ready⟩ := (cut r).mp hr
  exact ⟨((task r).mp re).2.1,ready⟩

end Bounding
end InfinitaryCombinatorics.CountableSupport
