import Formalizations.UniversalNull.ActualPrices
import Formalizations.UniversalNull.TruthDigits

/-! Choose the payoff name once for the entire first forcing and retain the exact section equation as a forced formula. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth RandomInput
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A') (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')

variable (ι : M.Domain → (Ext).Domain) (inj : Function.Injective ι)
    (all : ∀ a y, (Ext).mem y (ι a) ↔ ∃ x, M.mem x a ∧ ι x = y)
    (read : ∀ x, (Ext).mem x Γ ↔ ∃ p, Ω p ∧ ι p = x)
    (chk : ∀ a u, Check_d M b a u → Qval_d M B R B Ω u (ι a))
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) (And.left ez)
local_alias "member" => image_member_l ι inj all

variable (hw : M.IsOmega w) (py : pow P w) (names : FactorNames_d M B R A T t)
    (book : ClosedBook_d M w P L) (vp : Qval_d M B R B Ω t P')
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck : Check_d M b w k) (cl : Check_d M b L l)
    (cu : Check_d M b X u)
variable (tab : CoreTable_d pairs w P N I B R b k t l C G)
    (ff : fn h I D)
    (map : ∀ a Y, ent a Y h ↔ M.mem a I ∧ EventClosure_d M C S G a Y)
    (random : Full_d tar (ι w) P' A' T') (nat : (Ext).IsOmega (ι w))
variable (ground : BooleanZF.Cba_d pairs I J z) (data : CellPrice_d pairs w P N I J z g)
    (rows : RectRows_d pairs K D V F h g Q)
    (data' : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (top : ∀ p, M.mem p B → ent p b R)
    (ev : PoolEval_d M B b W r) (vr : Qval_d M B R B Ω r r')
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {D₀ K₀ F₀ Q₀ G₀ R₀ z₀ σ τ U₀ : M.Domain}

variable (M : Structure.{u}) in
set_predicate ActualName_d / actualName_m (w B R b W t A T D F z V K Q u) in M :=
  ⟪name_sat_l(B,u) ∧ ∃ G r k d f a v h q,
    gname_sat_l(B,b,G) ∧ poolEval_sat_l(B,b,W,r) ∧ check_sat_l(b,w,k) ∧
    check_sat_l(b,D,d) ∧ check_sat_l(b,F,f) ∧ check_sat_l(b,z,a) ∧ check_sat_l(b,V,v) ∧
    check_sat_l(b,K,h) ∧ check_sat_l(b,Q,q) ∧
    force_all_anchor_sat_l[⟨exactQuotes_m,exactQuotes_m_freeClosed⟩]
      (rowₛ[u,G,r,k,t,A,T,d,f,a,v,h,q],B,R,B)⟫

local_alias "ExB" => extension_l M zf B R B
local_alias "valB" => Qval_d M B R B
local_alias "tarB" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

def PriceView (b r w t A T D F z V K Q u G₀ : M.Domain) : Prop :=
  ∀ Ω, ∀ gs : Generic_d M B R B Ω, ∀ e : M.Domain → (ExB Ω).Domain,
    (∀ a v, Check_d M b a v → valB Ω v (e a)) →
    Function.Injective e → (∀ x y, (ExB Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) →
    ∀ v Γ f P' A' T', valB Ω u v → valB Ω G₀ Γ → valB Ω r f → valB Ω t P' →
    valB Ω A A' → valB Ω T T' →
    ExactQuotes_d (tarB (preserves_zfc_l ord Z gs)) v Γ f (e w) P' A' T' (e D) (e F) (e z) (e V) (e K) (e Q)

include ord step big reg alg pr coord base emb hw py names book rand old ck cl tab ff map ground
  data rows top onto in
theoremₛ actual_name :
    ∃ u, ActualName_d M w B R b W t A T D F z V K Q u ∧
      ∀ Ω, ∀ gs : Generic_d M B R B Ω, ∀ e : M.Domain → (ExB Ω).Domain,
        (∀ a v, Check_d M b a v → valB Ω v (e a)) →
        Function.Injective e → (∀ x y, (ExB Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) →
        ∀ v, valB Ω u v → ∃ Γ, (∀ x, (ExB Ω).mem x Γ ↔ ∃ p, Ω p ∧ e p = x) ∧
          QuotedLaw_d (tarB (preserves_zfc_l ord Z gs)) v Γ (e F) (e z) (e V) (e D) (e K) (e w) (e Q) := by
  obtain_dep ⟨G₀,ng⟩ := gname_exists_l zf step.base
  obtain_dep ⟨r,ev,nr⟩ := pool_eval Z step
  have nk := check_name_l M (check_range_l M zf) step.base ck
  obtain_dep ⟨DN,cD,nD,_⟩ := zf_check_l M zf step.base D
  obtain_dep ⟨FN,cF,nF,_⟩ := zf_check_l M zf step.base F
  obtain_dep ⟨zN,cz,nz,_⟩ := zf_check_l M zf step.base z
  obtain_dep ⟨VN,cV,nV,_⟩ := zf_check_l M zf step.base V
  obtain_dep ⟨KN,cK,nK,_⟩ := zf_check_l M zf step.base K
  obtain_dep ⟨QN,cQ,nQ,_⟩ := zf_check_l M zf step.base Q
  let ρ : Env M 12 := ⟨Surface.sp_cons G₀ (Surface.sp_cons r (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons DN (Surface.sp_cons FN (Surface.sp_cons zN (Surface.sp_cons VN (Surface.sp_cons KN (Surface.sp_cons QN (Fin.elim0)))))))))))),fun _ => B⟩
  have named : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases nr (Fin.cases nk (Fin.cases names.2.2.1 (Fin.cases names.1 (Fin.cases names.2.1 (Fin.cases nD (Fin.cases nF (Fin.cases nz (Fin.cases nV (Fin.cases nK (Fin.cases nQ (fun i => i.elim0))))))))))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z ord exactChoice ρ named
  have view : PriceView Z ord b r w t A T D F z V K Q u G₀ := by
    intro Ω gs e chk inj full v Γ r' P' A' T' vu vg vr vp va vt
    have nz := preserves_zfc_l ord Z gs
    have trace := gname_value_l zf ord gs ng vg e chk
    obtain_dep ⟨p,gp⟩ := gs.inhabited
    have gb := gs.upward _ _ gp step.base (top _ (gs.proper _ gp).1)
    let η : Env (ExB Ω) 12 := ⟨Surface.sp_cons Γ (Surface.sp_cons r' (Surface.sp_cons (e w) (Surface.sp_cons P' (Surface.sp_cons A' (Surface.sp_cons T' (Surface.sp_cons (e D) (Surface.sp_cons (e F) (Surface.sp_cons (e z) (Surface.sp_cons (e V) (Surface.sp_cons (e K) (Surface.sp_cons (e Q) (Fin.elim0)))))))))))),fun _ => Γ⟩
    have vals : ∀ i, valB Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vg (Fin.cases vr (Fin.cases (chk _ _ ck) (Fin.cases vp (Fin.cases va (Fin.cases vt (Fin.cases (chk _ _ cD) (Fin.cases (chk _ _ cF) (Fin.cases (chk _ _ cz) (Fin.cases (chk _ _ cV) (Fin.cases (chk _ _ cK) (Fin.cases (chk _ _ cQ) (fun i => i.elim0))))))))))))
    have law (Y : (ExB Ω).Domain) : Formula.satisfies (η.push Y) exactChoice.code.erase ↔
        ExactQuotes_d (tarB nz) Y Γ r' (e w) P' A' T' (e D) (e F) (e z) (e V) (e K) (e Q) := by
      have eq : exactChoice.code.erase = exactQuotes_m :=
        Definitional.ClosedFormula.erase_of_open exactQuotes_m exactQuotes_m_freeClosed
      rw [eq]
      exact exactQuotes_sat_l (tarB nz) (ZFC.models_zf_l nz) nz.1 (η.push Y)
    obtain_dep ⟨y,ok⟩ := actual_prices Z ord step big reg alg pr coord base emb gs va vt gb
      e inj full trace chk hw py names book vp rand old ck cl tab ff map ground data rows ev vr
    exact (law _).mp (pick Ω gs η vals _ vu ⟨y,(law _).mpr ok⟩)
  refine ⟨u,⟨nu,G₀,r,k,DN,FN,zN,VN,KN,QN,ng,ev,ck,cD,cF,cz,cV,cK,cQ,?_⟩,?_⟩
  · let ξ : Env M 13 := ⟨Surface.sp_cons u (Surface.sp_cons G₀ (Surface.sp_cons r (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Surface.sp_cons T (Surface.sp_cons DN (Surface.sp_cons FN (Surface.sp_cons zN (Surface.sp_cons VN (Surface.sp_cons KN (Surface.sp_cons QN (Fin.elim0))))))))))))),fun _ => B⟩
    have named' : ∀ i, Name_d M B (ξ.bound i) :=
      Fin.cases nu (Fin.cases ng.1 (Fin.cases nr (Fin.cases nk (Fin.cases names.2.2.1 (Fin.cases names.1 (Fin.cases names.2.1 (Fin.cases nD (Fin.cases nF (Fin.cases nz (Fin.cases nV (Fin.cases nK (Fin.cases nQ (fun i => i.elim0)))))))))))))
    intro p hp nz
    apply forces_countable_l ord zf enum onto exactQuotes_m exactQuotes_m_freeClosed ξ named' hp nz
    intro Ω gs gp η val
    have gb := gs.upward _ _ gp step.base (top _ hp)
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs gb
    have zz := preserves_zfc_l ord Z gs
    apply (exactQuotes_sat_l (tarB zz) (ZFC.models_zf_l zz) zz.1 η).mpr
    change ExactQuotes_d (tarB zz) (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5) (η.bound 6) (η.bound 7) (η.bound 8) (η.bound 9) (η.bound 10) (η.bound 11) (η.bound 12)
    have ew : η.bound 3 = e w := qval_unique_l (val 3) (chk _ _ ck)
    have eD : η.bound 7 = e D := qval_unique_l (val 7) (chk _ _ cD)
    have eF : η.bound 8 = e F := qval_unique_l (val 8) (chk _ _ cF)
    have ez₁ : η.bound 9 = e z := qval_unique_l (val 9) (chk _ _ cz)
    have eV : η.bound 10 = e V := qval_unique_l (val 10) (chk _ _ cV)
    have eK : η.bound 11 = e K := qval_unique_l (val 11) (chk _ _ cK)
    have eQ : η.bound 12 = e Q := qval_unique_l (val 12) (chk _ _ cQ)
    rw [ew,eD,eF,ez₁,eV,eK,eQ]
    exact view Ω gs e chk inj full _ _ _ _ _ _ (val 0) (val 1) (val 2) (val 4) (val 5) (val 6)
  intro Ω gs e chk inj full v vu
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := Ω) ng.1
  obtain_dep ⟨y,vr⟩ := name_value_l (R := R) (z := B) (U := Ω) nr
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  exact ⟨Γ,gname_value_l zf ord gs ng vg e chk,(view Ω gs e chk inj full v Γ y P' A' T' vu vg vr vp va vt).2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
