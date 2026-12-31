import Formalizations.UniversalNull.WeakConditioning
import Formalizations.UniversalNull.QuotientTrials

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
theoremₛ read_balanced (bal : Balanced_d pairs w B z L H F x r)
    {s' : N₁.Domain} (xs : Entry_d N₁ (e' x) s' v') :
    ValueEq_d N₁ (e' r) s' := by
  obtain_dep ⟨pr',G,T,K,U,cut,filt,rule,uf,sub,lim⟩ := uval
  have seed := trace_good Z od reg alg big emb mono Z' e' inj full gen trace cut
  exact agree Z od reg Z' e' inj full gen trace cut hw tr filt rule uf sub seed.2.2.1
    bal (pr'.2.1 _ _ xs).1 (lim _ _ xs)

include hw od gen reg alg big emb mono inj full trace uval in
theoremₛ read_stable (hx : M.mem x A)
    (yb : M.mem Y B) (hit : ∃ p, Ω p ∧ M.mem p Y)
    (hn : M.mem n w) (stable : Stable_d pairs B S z L H F n x Y) :
    ChargeHit_d N₁ v' (e' x) := by
  obtain_dep ⟨ch',G,T,K,U,cut,filt,rule,uf,sub,lim⟩ := uval
  have nat := image_omega_kp_l e' inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  obtain_dep ⟨_,_,ff⟩ := ch'.1
  obtain_dep ⟨s,_,xs⟩ := ff.2.2 _ ((imem).mpr hx)
  obtain_dep ⟨y,_,yy⟩ := emb.function.2.2 _ yb
  have yh := (trace_read Z Z' e' inj full trace cut _).mpr ⟨Y,y,yb,yy,hit,rfl⟩
  refine ⟨s,xs,positive_limit Z' nat uf sub (lim _ _ xs) ((imem).mpr hn)
    (conditioned_freq Z' rule yh ?_)⟩
  intro v vh le
  obtain_dep ⟨W,a,wb,wa,yes,rfl⟩ := (trace_read Z Z' e' inj full trace cut _).mp vh
  have wy := reflects Z alg big emb mono wa yy ((edge _ _ _).mpr le)
  exact check_often Z Z' e' inj full
    (stable W wb ((generic_completion Z od reg gen).proper _ ⟨wb,yes⟩).2 wy a wa)

include Z in
theoremₛ vote_from_hit (tr' : Trials_d pairs w J T K)
    (uf : FilterZF.Maximal_d (ℳ := M) T U) (sub : M.MemberSubset K U)
    (focus : Focus_d M F R G K) (yg : M.mem y G)
    (lim : Limit_d pairs w U F x r) (pos : NonzeroValue_d M r) :
    ∃ j, M.mem j J ∧ Samples.Vote_d M F x j ∧ Samples.Vote_d M F y j := by
  obtain_dep ⟨_,_,W,wh,ok⟩ := nonzero_freq Z lim pos
  obtain_dep ⟨V,vk,all⟩ := focus _ yg
  obtain_dep ⟨D,dt,dw,dv⟩ := common_trial uf wh (sub _ vk)
  obtain_dep ⟨X,sx⟩ := slice_exists Z F x D
  obtain_dep ⟨Y,prod',_,ff⟩ := ok D dw X sx
  obtain_dep ⟨dj,_,i,id'⟩ := tr'.1 _ dt
  obtain_dep ⟨a,ay,_⟩ := ff.1.2.2 i id'
  obtain_dep ⟨_,_,j,jx,_⟩ := (prod' a).mp ay
  obtain ⟨jd,vote⟩ := (sx _).mp jx
  exact ⟨j,dj _ jd,vote,all _ dv _ jd⟩

include od gen reg alg big emb mono pan tr inj full trace uval good in
theoremₛ read_hit (hx : M.mem x A) (yy : ent Y y L)
    (hit : ∃ p, Ω p ∧ M.mem p Y) (m : BooleanZF.Meet_d pairs A R x y a)
    (pos : ChargeHit_d N₁ v' (e' x)) : ChargeHit_d M f a := by
  obtain_dep ⟨_,G,T,K,U,cut,filt,rule,uf,sub,lim⟩ := uval
  have seed := trace_good Z od reg alg big emb mono Z' e' inj full gen trace cut
  have foc := conditioned_focus Z' (check_panel Z Z' e' inj full big pan) seed
    (check_refines Z e' inj full tr) rule
  have yg := (trace_read Z Z' e' inj full trace cut _).mpr
    ⟨Y,y,emb.function.input_mem_of_pairMember yy,yy,hit,rfl⟩
  obtain_dep ⟨s,xs,yes⟩ := pos
  obtain_dep ⟨i,hi,xi,yi⟩ := vote_from_hit Z' filt uf sub foc yg (lim _ _ xs) yes
  obtain_dep ⟨j,hj,rfl⟩ := (full J _).mp hi
  obtain_dep ⟨W,jw,xw⟩ := (Samples.Disintegration.check_vote Z Z' e' inj full).mp xi
  obtain_dep ⟨V,jv,yv⟩ := (Samples.Disintegration.check_vote Z Z' e' inj full).mp yi
  obtain_dep ⟨_,_,ff,st⟩ := pan
  obtain rfl := ff.1.2 _ _ _ jw jv
  exact good _ hj a ⟨W,jw,((st _ _ jw).2.2.1 _ hx _ (emb.function.output_mem_of_pairMember yy) _ m).mpr
    ⟨xw,yv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
