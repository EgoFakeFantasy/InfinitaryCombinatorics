import Formalizations.UniversalNull.BooleanRead

/-! The completion forces the identity for all event points. Both the
Boolean generic and the forest filter appear by name. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf
variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (ev : Evaluates_d M w P D V d A C B K L)
variable {H₁ H₀ : M.Domain}
    (high : ∀ p, M.mem p T → ent p b R)
    (table : LabelTable_d pairs w P T R D V d A K C H)
    (occ : Occurrences_d M T R C S H) (ff : fn F T B)
    (read : ∀ p U, ent p U F ↔ M.mem p T ∧ EventClosure_d M C S H p U)
    (rules : ForestRules_d (M := M) D V C S B I) (name : Birth.RuleName_d M C D B I r)
    (real : RealName_d M w T R b t) (map : Nmap_d M F t s)
    (bits : RowQuotient.Bits M w T R H₁ H₀)
    (split : Split_d M w T R H₁) (code : CodesName_d M w T R b t H₁)

variable (M : Structure.{u}) in
set_predicate MappedRead_d / mappedRead_m (w P H L t F r B O z C) in M :=
  ⟪∃ s g a q h l, nmap_sat_l(F,t,s) ∧ name_sat_l(B,s) ∧ gname_sat_l(B,C,g) ∧
    check_sat_l(C,w,a) ∧ check_sat_l(C,P,q) ∧ check_sat_l(C,H,h) ∧ check_sat_l(C,L,l) ∧
    force_all_anchor_sat_l[⟨booleanRead_m,booleanRead_m_freeClosed⟩] (rowₛ[g,r,a,q,h,l,s],B,O,z)⟫

include Z hw py src hb sys ord names step dst reg alg ev high table occ ff read rules name
    real bits split code in
theoremₛ force_boolean_read (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hc : M.mem c C) (great : ∀ p, M.mem p C → ent p c S) (nr : Name_d M B r) :
    MappedRead_d M w P H₁ L t F r B O z C := by
  have big := boolean_order Z alg
  have tc := (reg.1 C).mpr (full_open Z C S)
  obtain_dep ⟨F₀,f₀,reg₀,top₀,pr⟩ := completion_principal Z dst hc great reg
  obtain_dep ⟨s,map,ns,_⟩ := stage_nmap_l zf (occurrence_regular Z dst reg occ ff read) t
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf tc
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf tc w
  obtain_dep ⟨q,cq,nq,_⟩ := zf_check_l M zf tc P
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf tc H₁
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf tc L
  refine ⟨s,g,a,q,h,l,map,ns,ng,ca,cq,ch,cl,?_⟩
  intro Y hy nz
  apply forces_countable_l big zf enum onto _ booleanRead_m_freeClosed _
    (Fin.cases ng.1 (Fin.cases nr (Fin.cases na (Fin.cases nq
      (Fin.cases nh (Fin.cases nl (Fin.cases ns (fun i => i.elim0)))))))) hy nz
  intro Λ gc gy ξ val
  have exists_gen : ∃ Ψ, Generic_d M C S C Ψ ∧
      Λ = (fun U => M.mem U B ∧ ∃ x, Ψ x ∧ M.mem x U) :=
    ⟨Pull_generic_d M F₀ Λ,recover_completion Z dst reg alg f₀ reg₀ top₀ pr gc⟩
  obtain_dep ⟨Ψ,gen,eq⟩ := exists_gen
  subst Λ
  have gt := gc.upward Y C gy tc ((reg.2.2 Y C).mpr
    ⟨hy,tc,fun p hp => (((reg.1 Y).mp hy).1 p hp).1⟩)
  have ez := preserves_zfc_l big Z gc
  obtain_dep ⟨e,ce,all,inj⟩ := check_map_l big zf gc gt
  have gs := gname_value_l zf big gc ng (val 0) e ce
  have aw : ξ.bound 2 = e w := qval_unique_l (val 2) (ce w a ca)
  have qp : ξ.bound 3 = e P := qval_unique_l (val 3) (ce P q cq)
  have hh : ξ.bound 4 = e H₁ := qval_unique_l (val 4) (ce H₁ h ch)
  have ll : ξ.bound 5 = e L := qval_unique_l (val 5) (ce L l cl)
  apply (booleanRead_sat_l (pairing ez) ez.1 ξ).mpr
  change BooleanRead_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3) (ξ.bound 4) (ξ.bound 5) (ξ.bound 6)
  rw [aw,qp,hh,ll]
  exact boolean_read Z hw py src hb sys ord names step dst gen reg alg ev e ce inj all
    high table occ ff read rules name real map bits split code enum onto gs (val 1) (val 6)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
