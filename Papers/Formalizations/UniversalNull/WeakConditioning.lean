import Formalizations.UniversalNull.MarginalTrials
import Formalizations.UniversalNull.CheckedBoolean
import Formalizations.UniversalNull.BalancedLimit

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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e' : M.Domain → N₁.Domain)
    (inj : Function.Injective e') (full : ∀ q v, N₁.mem v (e' q) ↔ ∃ x, M.mem x q ∧ e' x = v)
    {γ' v' : N₁.Domain} (trace : ∀ v, N₁.mem v γ' ↔ ∃ p, Ω p ∧ e' p = v)
local_alias "tar" => kpair_interpretation_l N₁ (And.left Z') (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e' inj full (KP.exists_pair kp) Z'.1
local_alias "imem" => image_member_l e' inj full

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FilteredCharge_d / filteredCharge_m (v Γ w B L A R o J F H) bound in M using I₀ :=
  ⟪charge_sat_l(w,A,R,o,v) ∧ ∃ G T K U, traceBase_sat_l(B,L,Γ,G) ∧ trials_sat_l(w,J,T,K) ∧
    (∀ W, W ∈ K ↔ W ⊆ T ∧ conditioned_sat_l(F,R,G,H,T,W)) ∧
    FilterZF.maximal_sat_d(T,U) ∧ K ⊆ U ∧ ∀ x r, entry_sat_l(x,r,v) → Samples.limit_sat_l(w,U,F,x,r)⟫

include hw od gen reg alg big emb mono pan tr ultra live inj full trace in
theoremₛ condition_charge :
    ∃ v, FilteredCharge_d tar v γ' (e' w) (e' B) (e' L) (e' A) (e' R) (e' o) (e' J) (e' F) (e' H) := by
  obtain_dep ⟨G,cut⟩ := trace_exists Z' (image_function_l e' inj full emb.function) γ'
  have seed := trace_good Z od reg alg big emb mono Z' e' inj full gen trace cut
  have pf := check_panel Z Z' e' inj full big pan
  have ref := check_refines Z e' inj full tr
  let a := e' J
  let b := e' w
  obtainₛ T,ts := ⟪U ∈ 𝒫(a) | finite_sat_l(b,U) ∧ ∃ j, j ∈ U⟫ using tar
  have has : Available_d N₁ (e' F) G (e' H) T := by
    apply available_on_trace Z Z' e' inj full (w := w) (J := J) ts seed.1 tr ultra
    intro y yg
    obtain_dep ⟨Y,x,yb,yy,hit,eq⟩ := (trace_read Z Z' e' inj full trace cut _).mp yg
    obtain rfl := inj eq
    exact live _ _ ((generic_completion Z od reg gen).proper _ ⟨yb,hit⟩).2 yy
  obtain_dep ⟨K,filt,rule⟩ := condition_trials Z' (checked_algebra Z Z' e' inj full big) seed ref ts has
  have nat := image_omega_kp_l e' inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨U,uf,sub⟩ := FilterZF.uf_extend_l Z' nat filt.2.1 filt.2.2
  have tr' : Trials_d tar (e' w) (e' J) T U := ⟨filt.1,uf.1,uf.2.1⟩
  have ba := (boolean_iff Z').mp (transfer_finite_boolean Z Z' e' inj full big)
  obtain_dep ⟨v,charge,lim,_⟩ := panel_charge Z' nat ba pf tr' uf
  exact ⟨v,charge,G,T,K,U,cut,filt,rule,uf,sub,lim⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
