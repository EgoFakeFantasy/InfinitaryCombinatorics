import SlalomPreparation
import GuidedRequests

/-! The slalom instance of the common guarded fusion criterion. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Narrow

variable {ω W D V b p q r s f g h i j x y n k H Y : M.Domain}
open Bounding (Table Mark_d)
variable {u v Y₀ h₀ h₁ u₀ v₀ W₀ A₀ : M.Domain}

open RowQuotient
variable {α β γ B R C S δ F K N X E L A τ a m y₀ : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U
local_alias "atRow" => Miller.CheckedAt Z Property ω Y₀ b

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

/-- The countable-cofinality case. A single condition controls every
coordinate of an arbitrary table by one old slalom of the prescribed width. -/
theoremₛ countable_limit {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (family : Tests_d pairs ω Y₀)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    (cf : M.IsCofinality pairs ω γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    (before : Miller.AllBefore Z Property ω Y₀ b F K γ) :
    ∀ a Y, Test_d pairs ω a Y → Captures M ω a Y D V := by
  rintro A₀ Y ⟨pos,h₁,wide₁,spaceY⟩ H T safe p hp
  -- The successive costs are diagonalization in the quotient, absorption
  -- into the prefix ground, and the final diagonal over the hull.
  obtain_dep ⟨h₀,wide,outer⟩ := split_budget Z hw wide₁
  obtain_dep ⟨v₀,mid,bigger⟩ := split_budget Z hw wide
  obtain_dep ⟨u₀,width,inner⟩ := split_budget Z hw mid
  obtain_dep ⟨W,sp⟩ := space Z ω A₀ u₀
  obtain_dep ⟨W₀,sp₀⟩ := space Z ω A₀ h₀
  have pred : Predictors pairs ω A₀ u₀ W Y₀ H := ⟨family,pos,width,sp,safe⟩
  obtain_dep ⟨_,cofSeq⟩ := cf.hasCofinalSequence
  have lim := cofSeq.isLimitOrdinal
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨U,cofinal,size⟩ := (ZF.cf_omega_countable_l pairs zf hw).mp cf
  obtain_dep ⟨a,au,_⟩ := (cofinal.2.2 o).mp (hw.subset_limitOrdinal kp lim o ho)
  obtain_dep ⟨Q,_,cof,zero⟩ := ZF.cc_strict_cofinal_from_l pairs zf hw cofinal size au
  have ag := cofinal.2.1 a au
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z it.1 hd ag
  have row := it.1.stages a B R hb hr
  have term := it.1.stages γ D V hd hv
  have link := it.1.links a γ B R D V hb hr hd hv (lim.1.transitive.memberSubset ag)
  obtain_dep ⟨q,hq,qp,g,hg,live⟩ := live_dense Z enum onto hw row term.order link
    (before a ag B R hb hr) pred T hp
  obtain_dep ⟨u,ub,rest⟩ := link.restrict q hq
  obtain_dep ⟨Y,small,seed⟩ := add_four Z hw size Q a q u
  obtain_dep ⟨χ,I,N,h,hull,inc,wn,bn,pil,hh,gh,gn,moves⟩ :=
    prepare Z enum onto hw pred inner mid bigger wide outer sp₀ rule pr it hd hv before T hg small
  obtain ⟨_,qn,an,nh,un⟩ := seed N inc
  obtain_dep ⟨m,mu,master⟩ := master_below Z it.1 hb hr bn (pil a an) ub un
  obtain_dep ⟨K',quot⟩ := row_quot_exists_l zf row.base a D N
  obtain_dep ⟨τ,check,name,_⟩ := zf_check_l M zf row.base q
  obtain_dep ⟨x,code⟩ := (pairs).total m τ
  have mem := row_quot_check_l zf row.order row.base quot hq nh ub rest check mu.1 mu.2.2
  have state : Row_pr_state_d pairs a B R b D N x := ⟨m,τ,K',code,master,name,quot,mem⟩
  let good := fun B => Guard_d M ω B D V H W N h
  have init := Guided.start Z good row qp (show Guard_d M ω B D V H W N h q from ⟨g,hg,gn,gh,live⟩) code check state
  let η := ((((Definable.nilEnv V).push V).push H).push p).push h
  let ψ : BinarySchema 4 := {
    code := closedₛ initial_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read k r : ψ.denote η k r ↔ Initial_d M V H p h k r :=
    readₛ initial_sat_l M Z.1 ((η.push k).push r) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨E,L,seq,tasks⟩ := request_graph Z ψ η ω D (Initial_d M V H p h) read
  have thread := Guided.serial Z good enum onto it.1 hd hv hull pil cof qn wn
    (zero b it.1.empty) hb hr hp (fun k r => Hit_d M H k r h) (by
      intro C E
      obtainₛ Y,cut := ⟪r ∈ E | guard_sat_l(ω,C,D,V,H,W,N,h,r)⟫
      exact ⟨Y,cut⟩) moves state init seq tasks (parameters ω W H h p) invariant
    (invariant_law Z F K b D V N Q E ω W H h p)
  obtain_dep ⟨s,hs,sp,cover⟩ := dense_requests Z hw rule it lim hd hv enum onto hp
    (fun i Y r iy hy => ((tasks i Y iy r).mp hy).2.1) thread
  refine ⟨s,hs,sp,h,(spaceY h).mpr hh,?_⟩
  intro i hi r hr rs
  obtain_dep ⟨j,ji,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨X,t,jx,ht,tr,v,vx,hv,tv⟩ := cover j hj r hr rs
  have hit := ((tasks j X jx v).mp vx).2.2
  exact ⟨t,ht,tr,hit_down T hv ht tv hit i ji.predecessor_mem⟩

end Narrow

end InfinitaryCombinatorics.CountableSupport
