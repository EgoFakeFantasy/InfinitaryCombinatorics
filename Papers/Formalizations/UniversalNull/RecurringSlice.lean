import Formalizations.UniversalNull.WeakDisintegration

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
variable (uval : FilteredCharge_d tar v' γ' (e' w) (e' B) (e' L) (e' A) (e' R) (e' o)
      (e' J) (e' F) (e' H))
    (good : ∀ j, M.mem j J → ∀ x, Samples.Vote_d M F x j → ChargeHit_d M f x)

include hw od gen reg alg big emb mono tr inj full trace uval in
theoremₛ recurring_slice (n k : Mesh Z hw)
    {s' : N₁.Domain} (xs : Entry_d N₁ (e' x) s' v') (nk : Entry_d N₁ (e' n.val) (e' k.val) s')
    (wb : M.mem W B) (hit : ∃ p, Ω p ∧ M.mem p W) :
    ∃ Y y, M.mem Y B ∧ Y ≠ z ∧ ent Y W S ∧ ent Y y L ∧
      ∀ V, M.mem V H → ∃ D, M.mem D V ∧ ∃ U, Slice_d M F y D U ∧
      ∃ X, Slice_d M F x U X ∧ Band_d pairs n.val k.val U X := by
  obtain_dep ⟨_,G,T,K,U,cut,filt,rule,uf,sub,lim⟩ := uval
  obtain_dep ⟨a,_,wa⟩ := emb.function.2.2 _ wb
  have ag := (trace_read Z Z' e' inj full trace cut _).mpr ⟨W,a,wb,wa,hit,rfl⟩
  obtain_dep ⟨v,vh,va,seen⟩ := conditioned_cell_below Z' ag rule uf sub (lim _ _ xs) nk
  obtain_dep ⟨Y,y,yb,yy,meet,rfl⟩ := (trace_read Z Z' e' inj full trace cut _).mp vh
  have nz := ((generic_completion Z od reg gen).proper Y ⟨yb,meet⟩).2
  have nat := image_omega_kp_l e' inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  refine ⟨Y,y,yb,nz,reflects Z alg big emb mono yy wa ((edge _ _ _).mpr va),yy,?_⟩
  intro V vh
  obtain_dep ⟨d,dv,u,ut,sl,X',sx,cell⟩ := seen _ ((imem).mpr vh)
  obtain_dep ⟨D,hd,rfl⟩ := (full V _).mp dv
  obtain_dep ⟨Q,st⟩ := slice_exists Z F y D
  have eq := slice_unique Z' sl (check_slice Z Z' e' inj full st)
  subst u
  obtain_dep ⟨X,hx⟩ := slice_exists Z F x Q
  have eq' := slice_unique Z' sx (check_slice Z Z' e' inj full hx)
  subst X'
  have ft := slice_fin Z (tr.1 _ (tr.2.1.1 V vh D hd)).2.1 st
  exact ⟨D,hd,Q,st,X,hx,reflect_band Z Z' e' inj full hw nat n k ft (filt.1 _ ut).2.1 (slice_sub hx)
    (within Z' nat ((imem).mpr n.mem) cell)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
