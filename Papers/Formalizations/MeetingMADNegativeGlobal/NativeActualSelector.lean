import Formalizations.MeetingMADNegativeGlobal.NativeFactorValidity

namespace Formalizations.MeetingMADNegativeGlobal.StageFactor
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Jensen
open Formalizations.MeetingMADNegativeInner
universe u
set_option maxHeartbeats 0
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable (θ : UnarySchema 8)
variable {g κ om γ S book K W h P : M.Domain}
local_alias "ρ" => globalEnv g κ om γ S book K W h

/-- For each actual earlier history, the single fixed formula selects
exactly one genuine name triple, and forces order/proper/top facts.
It does not assume a property of the subsequent entire iteration. -/
theorem indexed_proper (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (seq : Diamond.Sequence_d γ S P book)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (spec : Valid.{u} θ) :
    IndexedFactor.Proper Z (selector θ) ρ := by
  intro α F L b sys β B R succ ib ir
  let st := sys.stages β B R ib ir
  have oa := sys.conditions.1.mem succ.predecessor_mem
  obtain_dep ⟨A,T,t,raw,unique⟩ := stage_names_exist_unique Z θ
    (g:=g) (κ:=κ) (om:=om) (K:=K) (W:=W) (h:=h) (F:=F) (L:=L) vl seq spec.total st oa succ sys.empty
  obtain_dep ⟨r,cw,ck,cW,ch,ca,input,wo,ko,Wo,ho,ao,cand⟩ := stage_selected Z θ oa succ raw
  obtain_dep ⟨na,nt,nu,force⟩ := (candidates_iff θ).mp cand
  refine ⟨A,T,t,(selector_read Z θ).mpr raw,na,nt,nu,?_,?_,?_,?_⟩
  · apply force_from_all_actual_generics Z enum onto st.order st.base
      (fun eq => KP.mem_irrefl_d kp B (eq ▸ st.base))
      (preord_m .newest (.bound 1)) (preord_m_freeClosed _ _ rfl rfl)
      (ord_env_l M A T) (Fin.cases na (Fin.cases nt (fun i => Fin.elim0 i))) na
    intro G gen gb ν vals
    let C := preserves_zfc_l st.order Z gen
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
      evaluate_stage Z θ st oa succ sys.empty raw gen
    obtain_dep ⟨pre,_,_,_,_,_⟩ := spec.valid _ C η J Q u good
    have eqQ := qval_unique_l vq (vals 0)
    have eqJ := qval_unique_l vj (vals 1)
    apply (preord_sat_l C.1 ν .newest (.bound 1)).mpr
    change Preord_d _ (ν.bound 0) (ν.bound 1)
    rw [← eqQ,← eqJ]
    exact pre
  · apply force_from_all_actual_generics Z enum onto st.order st.base
      (fun eq => KP.mem_irrefl_d kp B (eq ▸ st.base))
      (top_m (.bound 1) (.bound 2) .newest) (top_m_freeClosed _ _ _ rfl rfl rfl)
      (top_env_l A T t) (Fin.cases nu (Fin.cases na (Fin.cases nt (fun i => Fin.elim0 i)))) na
    intro G gen gb ν vals
    let C := preserves_zfc_l st.order Z gen
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
      evaluate_stage Z θ st oa succ sys.empty raw gen
    obtain_dep ⟨_,top,_,_,_,_⟩ := spec.valid _ C η J Q u good
    have eqQ := qval_unique_l vq (vals 1)
    have eqJ := qval_unique_l vj (vals 2)
    have eqU := qval_unique_l vu (vals 0)
    apply (top_sat_l C.1 ν (.bound 1) (.bound 2) .newest).mpr
    change Top_d (ν.bound 1) (ν.bound 2) (ν.bound 0)
    rw [← eqQ,← eqJ,← eqU]
    exact top
  · apply force_from_all_actual_generics Z enum onto st.order st.base
      (fun eq => KP.mem_irrefl_d kp B (eq ▸ st.base))
      (proper_exists_m .newest (.bound 1)) (proper_exists_m_freeClosed _ _ rfl rfl)
      (ord_env_l M A T) (Fin.cases na (Fin.cases nt (fun i => Fin.elim0 i))) na
    intro G gen gb ν vals
    let C := preserves_zfc_l st.order Z gen
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
      evaluate_stage Z θ st oa succ sys.empty raw gen
    obtain_dep ⟨_,_,proper,_,_,_⟩ := spec.valid _ C η J Q u good
    have eqQ := qval_unique_l vq (vals 0)
    have eqJ := qval_unique_l vj (vals 1)
    apply (proper_exists_sat_l (pairing C) C.1 ν .newest (.bound 1)).mpr
    change Proper_exists_d (pairing C) (ν.bound 0) (ν.bound 1)
    rw [← eqQ,← eqJ]
    exact proper
  · intro A' T' t' r'
    exact unique A' T' t' ((selector_read Z θ).mp r')

theorem indexed_laver (spec : Valid.{u} θ) :
    IndexedFactor.LocallyLaver Z (selector θ) ρ := by
  intro α F L B R b sys β succ ib ir A T t raw G gen
  let st := sys.stages β B R ib ir
  have oa := sys.conditions.1.mem succ.predecessor_mem
  let C := preserves_zfc_l st.order Z gen
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
    evaluate_stage Z θ st oa succ sys.empty ((selector_read Z θ).mp raw) gen
  intro _N Q' J' u' vq' vj' vu'
  have eqQ := qval_unique_l vq' vq
  have eqJ := qval_unique_l vj' vj
  have eqU := qval_unique_l vu' vu
  subst Q'
  subst J'
  subst u'
  exact (spec.valid _ C η J Q u good).2.2.2.2.2

theorem indexed_separative (spec : Valid.{u} θ) :
    IndexedFactor.LocallySeparative Z (selector θ) ρ := by
  intro α F L B R b sys β succ ib ir A T t raw G gen
  let st := sys.stages β B R ib ir
  have oa := sys.conditions.1.mem succ.predecessor_mem
  let C := preserves_zfc_l st.order Z gen
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
    evaluate_stage Z θ st oa succ sys.empty ((selector_read Z θ).mp raw) gen
  intro _N Q' J' vq' vj'
  have eqQ := qval_unique_l vq' vq
  have eqJ := qval_unique_l vj' vj
  subst Q'
  subst J'
  exact (spec.valid _ C η J Q u good).2.2.2.1

theorem indexed_realSized (spec : Valid.{u} θ) :
    IndexedFactor.LocallyRealSized Z (selector θ) ρ := by
  intro α F L B R b sys β succ ib ir A T t raw G gen
  let st := sys.stages β B R ib ir
  have oa := sys.conditions.1.mem succ.predecessor_mem
  let C := preserves_zfc_l st.order Z gen
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,η,vs,Q,J,u,vq,vj,vu,good⟩ :=
    evaluate_stage Z θ st oa succ sys.empty ((selector_read Z θ).mp raw) gen
  intro _N _C Q' vq'
  have eqQ := qval_unique_l vq' vq
  subst Q'
  exact (spec.valid _ C η J Q u good).2.2.2.2.1

#print axioms indexed_proper
#print axioms indexed_laver
#print axioms indexed_separative
#print axioms indexed_realSized
end Formalizations.MeetingMADNegativeGlobal.StageFactor
