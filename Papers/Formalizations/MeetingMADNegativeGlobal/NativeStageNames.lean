import Formalizations.MeetingMADNegativeGlobal.NativeCanonicalFactor
import Formalizations.MeetingMADNegativeInner.StageInput
import YesMetaZFC.Model.Forcing.Reflection.Criterion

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

namespace StageFactor
variable (θ : UnarySchema 8)

variable (I : kpair_convention_l.Interpretation M) (Kp : M.Models KP) (θ : UnarySchema 8) in
set_predicate StageNames_d / stageNames_m
    (g κ om γ S book K W h δ F L B R b A T t) in M using I,Kp,θ :=
  ⟪∃ α r cw ck cW ch ca q p, Formula.satisfies_isSuccessor_iff(δ,α) ∧ stageInput_sat_l(g,κ,om,γ,S,book,α,F,L,b,B,r) ∧
    check_sat_l(b,om,cw) ∧ check_sat_l(b,K,ck) ∧ check_sat_l(b,W,cW) ∧
    check_sat_l(b,h,ch) ∧ check_sat_l(b,α,ca) ∧
    kpair_sat_l(q,T,t) ∧ kpair_sat_l(p,A,q) ∧ leastNames_sat_l(B,R,cw,ck,cW,ch,ca,r,p)⟫

/-- One fixed finite formula for the complete chronological selector,
reading the literal full earlier row system and the diamond book. -/
noncomputable def selector : BinarySchema (9+7) := {
  code := closedₛ[by exact stageNames_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] stageNames_m θ (.bound 17) (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

noncomputable def globalEnv (g κ om γ S book K W h : M.Domain) : Env M 9 :=
  (((((((((Definable.nilEnv g).push g).push κ).push om).push γ).push S).push book).push K).push W).push h

variable {g κ om γ S book K W h α δ F L B R b A T t : M.Domain}

include Z in
theorem selector_read :
    IndexedFactor.names (selector θ) (globalEnv g κ om γ S book K W h) α F L B R b A T t ↔
      StageNames_d pairs θ g κ om γ S book K W h α F L B R b A T t := by
  simp only [IndexedFactor.names,selector,schema_eval,stageNames_sat_l pairs kp θ Z.1]
  rfl

include Z in
/-- Read actual checks and the actual decoded graph from a selected
stage, and the forcing assertion for exactly those names. -/
theorem stage_selected (oa : M.IsOrdinal α) (succ : M.SuccessorOf δ α)
    (raw : StageNames_d pairs θ g κ om γ S book K W h δ F L B R b A T t) :
    ∃ r cw ck cW ch ca,
      StageInput_d pairs g κ om γ S book α F L b B r ∧
      Check_d M b om cw ∧ Check_d M b K ck ∧ Check_d M b W cW ∧
      Check_d M b h ch ∧ Check_d M b α ca ∧
      CandidateNames_d θ B R cw ck cW ch ca r A T t := by
  obtain_dep ⟨α',r,cw,ck,cW,ch,ca,q,p,succ',input,wo,ko,Wo,ho,ao,key,key',least⟩ := raw
  have ea := Structure.SuccessorOf.predecessor_eq Z.1 oa succ succ'
  subst α'
  obtain_dep ⟨A',T',t',q',keyT,keyA,cand⟩ := least.1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key' keyA
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key keyT
  exact ⟨r,cw,ck,cW,ch,ca,input,wo,ko,Wo,ho,ao,cand⟩

include Z in
theorem stage_names_exist_unique (vl : M.SatisfiesSentence Axioms.vl_axiom)
    {P : M.Domain} (seq : Diamond.Sequence_d γ S P book)
    (total : Total.{u} θ)
    (row : Row_stage_d M α B R b) (oa : M.IsOrdinal α) (succ : M.SuccessorOf δ α) (empty : ∀ x, ¬ M.mem x b) :
    ∃ A T t, StageNames_d pairs θ g κ om γ S book K W h δ F L B R b A T t ∧
      ∀ A' T' t', StageNames_d pairs θ g κ om γ S book K W h δ F L B R b A' T' t' →
        A' = A ∧ T' = T ∧ t' = t := by
  obtain_dep ⟨r,input,nr,ur⟩ := stageInput_exists_unique Z
    (g:=g) (w:=κ) (om:=om) (γ:=γ) (F:=F) (H:=L) (α:=α) seq row.base empty
  obtain_dep ⟨cw,wo,nw⟩ := zf_check_l M zf row.base om
  obtain_dep ⟨ck,ko,nk⟩ := zf_check_l M zf row.base K
  obtain_dep ⟨cW,Wo,nW⟩ := zf_check_l M zf row.base W
  obtain_dep ⟨ch,ho,nh⟩ := zf_check_l M zf row.base h
  obtain_dep ⟨ca,ao,na⟩ := zf_check_l M zf row.base α
  have names : ∀ i, Name_d M B ((env6 B cw ck cW ch ca r).bound i) :=
    Fin.cases nr (Fin.cases na.1 (Fin.cases nh.1 (Fin.cases nW.1 (Fin.cases nk.1 (Fin.cases nw.1 (fun i => Fin.elim0 i))))))
  obtain_dep ⟨p,least⟩ := least_names_exists Z θ vl row.order total names
  obtain_dep ⟨A,T,t,q,key,key',cand⟩ := least.1
  refine ⟨A,T,t,⟨α,r,cw,ck,cW,ch,ca,q,p,succ,input,wo,ko,Wo,ho,ao,key,key',least⟩,?_⟩
  intro A' T' t' other
  obtain_dep ⟨α',r',cw',ck',cW',ch',ca',q',p',succ',input',wo',ko',Wo',ho',ao',kt,ka,least'⟩ := other
  have ea := Structure.SuccessorOf.predecessor_eq Z.1 oa succ succ'
  subst α'
  have er := ur r' input'
  subst r'
  have ec := check_unique_l M Z.1 (check_ind_l M zf) b om cw' cw wo' wo
  subst cw'
  have ec := check_unique_l M Z.1 (check_ind_l M zf) b K ck' ck ko' ko
  subst ck'
  have ec := check_unique_l M Z.1 (check_ind_l M zf) b W cW' cW Wo' Wo
  subst cW'
  have ec := check_unique_l M Z.1 (check_ind_l M zf) b h ch' ch ho' ho
  subst ch'
  have ec := check_unique_l M Z.1 (check_ind_l M zf) b α ca' ca ao' ao
  subst ca'
  have eq := least_names_unique Z θ least' least
  subst p'
  obtain ⟨eA,eq⟩ := kpair_injective_l M ka key'
  subst q'
  obtain ⟨eT,et⟩ := kpair_injective_l M kt key
  exact ⟨eA,eT,et⟩

#print axioms selector_read
#print axioms stage_selected
#print axioms stage_names_exist_unique
end StageFactor
end Formalizations.MeetingMADNegativeGlobal
