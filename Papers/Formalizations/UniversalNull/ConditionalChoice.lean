import Formalizations.UniversalNull.ConditionalHit
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.ForceCharge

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
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh
variable {Γ H' A' B' U' T' K' : M.Domain}
variable (reg : Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z) (big : BooleanZF.Cba_d pairs A R o)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (mono : ∀ Y W y, ent Y y L → ent W y L → Y = W)
    (pg : Probability_d pairs w B S z g)
    (exh : Exhaustive_d pairs w B S z g) (ch : Charge_d pairs w A R o f)
    (margin : ∀ Y y r s, ent Y y L → ent Y r g → ent y s f → ValueEq_d M r s)
    (pan : Panel_d pairs A R o J F) (tr : Trials_d pairs w J I H)
    (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (exhaust : Exhaust_d pairs w B S z L H F)
    (live : ∀ Y y, Y ≠ z → ent Y y L → ∃ n, M.mem n w ∧ Frequent_d pairs H F n y)
    (source : ∀ x, ChargeHit_d M f x → ∃ n, M.mem n w ∧ Frequent_d pairs H F n x)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)
    (factors : ∀ x r, M.mem x A → Factor_d pairs w B z L A R f x r → Balanced_d pairs w B z L H F x r)

def filteredChoice : UnarySchema 10 :=
  {code := closedₛ[filteredCharge_m_freeClosed] filteredCharge_m}

def FilteredView (b w B L A R o J F H t : M.Domain) : Prop :=
  ∀ Ω, ∀ gs : Generic_d M D V D Ω, ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) →
    ∀ v, valD Ω t v → ∃ Γ, (∀ x, (atD Ω).mem x Γ ↔ ∃ p, Ω p ∧ e p = x) ∧
      FilteredCharge_d (interp (ezD gs)) v Γ (e w) (e B) (e L) (e A) (e R) (e o) (e J) (e F) (e H)

include hw od hb top reg alg big emb mono pan tr ultra live onto in
theoremₛ choose_conditional :
    ∃ t, NamedCharge_d M w D V b A R o t ∧ FilteredView Z od b w B L A R o J F H t := by
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨wN,cw,nw,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨BN,cB,nB,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨LN,cL,nL,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨AN,cA,nA,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨RN,cR,nR,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨oN,co,no,_⟩ := zf_check_l M zf hb o
  obtain_dep ⟨JN,cJ,nJ,_⟩ := zf_check_l M zf hb J
  obtain_dep ⟨FN,cF,nF,_⟩ := zf_check_l M zf hb F
  obtain_dep ⟨HN,cH,nH,_⟩ := zf_check_l M zf hb H
  let ρ : Env M 10 := ⟨Surface.sp_cons G (Surface.sp_cons wN (Surface.sp_cons BN (Surface.sp_cons LN (Surface.sp_cons AN (Surface.sp_cons RN (Surface.sp_cons oN (Surface.sp_cons JN (Surface.sp_cons FN (Surface.sp_cons HN (Fin.elim0)))))))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases nw (Fin.cases nB (Fin.cases nL (Fin.cases nA (Fin.cases nR (Fin.cases no (Fin.cases nJ (Fin.cases nF (Fin.cases nH (fun i => i.elim0))))))))))
  obtain_dep ⟨t,nt,pick⟩ := choose_value Z od filteredChoice ρ names
  have out : FilteredView Z od b w B L A R o J F H t := by
    intro Ω gs e chk inj full v vt
    obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
    have trace := gname_value_l zf od gs ng vg e chk
    refine ⟨Γ,trace,?_⟩
    let η : Env (atD Ω) 10 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e w) (Surface.sp_cons (e B) (Surface.sp_cons (e L) (Surface.sp_cons (e A) (Surface.sp_cons (e R) (Surface.sp_cons (e o) (Surface.sp_cons (e J) (Surface.sp_cons (e F) (Surface.sp_cons (e H) (Fin.elim0)))))))))),fun _ => Γ⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vg (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cB) (Fin.cases (chk _ _ cL) (Fin.cases (chk _ _ cA) (Fin.cases (chk _ _ cR) (Fin.cases (chk _ _ co) (Fin.cases (chk _ _ cJ) (Fin.cases (chk _ _ cF) (Fin.cases (chk _ _ cH) (fun i => i.elim0))))))))))
    have zz := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) filteredChoice.code.erase ↔
        FilteredCharge_d (interp zz) Y Γ (e w) (e B) (e L) (e A) (e R) (e o) (e J) (e F) (e H) := by
      have eq : filteredChoice.code.erase = filteredCharge_m :=
        Definitional.ClosedFormula.erase_of_open filteredCharge_m filteredCharge_m_freeClosed
      rw [eq]
      exact filteredCharge_sat_l (interp zz) zz.1 (η.push Y)
    obtain_dep ⟨u,ok⟩ := condition_charge Z hw od gs reg alg big emb mono pan tr ultra live zz e inj full trace
    exact (law _).mp (pick Ω gs η vals _ vt ⟨u,(law _).mpr ok⟩)
  refine ⟨t,force_charge Z od hb top enum onto nt ?_,out⟩
  intro Ω gs e chk inj full v vt
  obtain_dep ⟨_,_,ok⟩ := out _ gs e chk inj full _ vt
  exact ok.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
