import Formalizations.UniversalNull.ForceChargeHit
import Formalizations.UniversalNull.ChargeDetection
import Formalizations.UniversalNull.GenericBoolean

/-! Generic truth on the common algebra bounds every positivity event by its projection. -/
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
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
variable (left : Projection_d pairs C S P W f) (alg : BooleanZF.Cba_d pairs A R z)
    (part : PositivePart_d M A R z C S) (act : Action_d pairs A R J U)
    (sec : Section_d pairs C S P W f I)
    (fix : ∀ p, M.mem p C → (M.mem p U ↔ ∃ i, ent i p I))
variable (right : Projection_d pairs D V P W g) (base : BooleanZF.Cba_d pairs B L o)
    (pos : PositivePart_d M B L o D V) (sct : Section_d pairs D V P W g K)
    (nt : NamedCharge_d M w D V b A R z t)

variable (M : Structure.{u}) in
set_predicate TruthOn_d / truthOn_m (D V b I K t) in M :=
  ⟪∀ i x y, entry_sat_l(i,x,I) → entry_sat_l(i,y,K) → ∀ p ∈ D,
    chargeAt_sat_l(D,V,b,t,x,p) → entry_sat_l(p,y,V)⟫

include od hb top base pos sct nt in
theoremₛ truth_on (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (live : ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
      Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
      ∀ v, valD Ω t v → ∀ i x y, ent i x I → ent i y K → ChargeHit_d (atD Ω) v (e x) → Ω y) :
    TruthOn_d M D V b I K t := by
  intro i x y ix iy p hp hit
  have hy := sct.1.output_mem_of_pairMember iy
  refine (pos.2 _ _).mpr ⟨hp,hy,reflect_order Z base pos enum onto
    ((pos.1 _).mp hp).1 ((pos.1 _).mp hy).1 ?_⟩
  intro Ω gs gp
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨v,vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  exact live _ gs e chk inj full _ vt _ _ _ ix iy
    ((charge_hit_truth Z od gs hb e chk x vt).mp ⟨p,gp,hit⟩)

include hw od hb top alg nt in
theoremₛ charge_at_mono (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hp : M.mem p D) (hy : M.mem y A) (xy : ent x y R) (hit : ChargeAt_d M D V b t x p) :
    ChargeAt_d M D V b t y p := by
  apply (must_hit Z od hb top enum onto nt.1 hp).mpr
  intro Ω gs gp e chk inj full v vt
  obtain_dep ⟨r,xr,pos⟩ := (charge_hit_truth Z od gs hb e chk x vt).mp ⟨p,gp,hit⟩
  have ez := ezD gs
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have fa := (boolean_iff ez).mp (transfer_finite_boolean Z ez e inj full alg)
  have ch := read_charge Z od gs hb top e chk nt vt
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtain_dep ⟨s,_,ys⟩ := ff.2.2 _ ((image_member_l e inj full).mpr hy)
  have le := (image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp xy
  exact ⟨s,ys,le_positive ez hw' (ch.2.1 _ _ xr).1 (ch.2.1 _ _ ys).1
    (weak_mono ez hw' fa ch xr ys le) pos⟩

include hw od hb top left alg part sec right sct nt in
theoremₛ state_upper (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (op : Cond_order_d M P W P) (agree : TruthOn_d M D V b I K t)
    (x : M.Domain) (hx : M.mem x C) (p : M.Domain) (hp : M.mem p D) (hit : ChargeAt_d M D V b t x p) :
    ∃ i j, ent x i f ∧ ent p j g ∧ ent j i W := by
  obtain_dep ⟨i,hi,xi⟩ := left.1.2.2 _ hx
  obtain_dep ⟨j,_,pj⟩ := right.1.2.2 _ hp
  obtain_dep ⟨a,ha,ia⟩ := sec.1.2.2 _ hi
  obtain_dep ⟨d,_,id⟩ := sct.1.2.2 _ hi
  have xa := ((part.2 _ _).mp ((sec.2.2 _ _ _ _ xi ia).mpr (op.refl _ hi))).2.2
  have hit' := charge_at_mono Z hw od hb top alg nt enum onto hp ((part.1 _).mp ha).1 xa hit
  exact ⟨i,j,xi,pj,(sct.2.2 _ _ _ _ pj id).mp (agree i a d ia id p hp hit')⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
