import Formalizations.UniversalNull.FibreCharge

/-! Average on the actual quotient and characterize the result by the original conditions surviving in the projected generic. -/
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
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
variable (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e)
    (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P')
    {Ξ : (atD Ω).Domain → Prop} (gg : Generic_d (atD Ω) P' S' P' Ξ)
local_alias "atP" => extension_l (atD Ω) (preserves_zf_l od zf gen) P' S' P' Ξ
open Samples Samples.Pricing
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "ez'" => preserves_zfc_l small ez gg
local_alias "itp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "oldG" => fun p => Ξ (e p)
local_alias "en" => Entry_d (atD Ω)
variable (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (nt : NamedCharge_d M w C S c A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {H' t' : (atD Ω).Domain}
    (view : PoolView Z ez e C S E P' S' H') (row : en (e t) t' H')

include oc pr inj src op small hc high nt onto view row in
theoremₛ fibre_positive (x : M.Domain) :
    (∃ q, (atD Ω).mem q P' ∧ ChargeAt_d (atD Ω) P' S' (e c) t' (e x) q) ↔
      ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ChargeAt_d M C S c t x p := by
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  obtain ⟨hc',high'⟩ := quotient_top Z pr gen e src op hc high
  have both (Ξ) (gg : Generic_d (atD Ω) P' S' P' Ξ) :
      (∃ q, Ξ q ∧ ChargeAt_d (atD Ω) P' S' (e c) t' (e x) q) ↔
      ∃ p, Ξ (e p) ∧ ChargeAt_d M C S c t x p := by
    obtain_dep ⟨r,gr⟩ := gg.inhabited
    obtain_dep ⟨j,cj,_,_⟩ := check_map_l small (ZFC.models_zf_l ez) gg
      (gg.upward _ _ gr hc' (high' _ (gg.proper _ gr).1))
    obtain_dep ⟨u,vu⟩ := name_value_l (R := S') (z := P') (U := Ξ) (view.2.1 _ _ row)
    exact (charge_hit_truth ez small gg hc' j cj (e x) vu).trans
      ((pool_charge Z od oc gen e small gg hc high nt view row j cj u vu).2 x)
  constructor
  · rintro ⟨q,hq,h⟩
    obtain_dep ⟨Ξ,gg,gq⟩ := internal_generic_l small lst all hq (proper ez hq)
    obtain_dep ⟨p,gp,hit⟩ := (both _ gg).mp ⟨q,gq,h⟩
    obtain_dep ⟨r,hr,ar,rp⟩ := (src _).mp (gg.proper _ gp).1
    obtain rfl := inj rp
    exact ⟨_,hr,ar,hit⟩
  rintro ⟨p,hp,ap,hit⟩
  have hp' := (src _).mpr ⟨p,hp,ap,rfl⟩
  obtain_dep ⟨Ξ,gg,gp⟩ := internal_generic_l small lst all hp' (proper ez hp')
  obtain_dep ⟨q,gq,h⟩ := (both _ gg).mpr ⟨p,gp,hit⟩
  exact ⟨q,(gg.proper _ gq).1,h⟩

include hw oc pr hb top chk inj full src op small hc high nt onto in
theoremₛ fibre_average (fa : Fa_d pairs w D V b C S f) :
    ∃ v, Charge_d (itp ez) (e w) (e A) (e R) (e z) v ∧
      ∀ x, M.mem x A → (ChargeHit_d (atD Ω) v (e x) ↔
        ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ ChargeAt_d M C S c t x p) := by
  obtainₛ E,one := ⟪{t}⟫
  obtain_dep ⟨H',view⟩ := pool_view Z od oc pr gen hb top e chk inj full src op small enum onto E
  obtain_dep ⟨t',row⟩ := view.1 t ((one _).mpr rfl)
  have name := fibre_charge Z od oc pr gen e src op small hc high nt enum onto view row
  have pay := read_paid Z od oc pr gen hb top fa e chk inj full src op small
  obtain_dep ⟨lst,all⟩ := extension_countable_l zf (B := D) (R := V) (z := D) (G := Ω) enum onto
  obtain ⟨hc',high'⟩ := quotient_top Z pr gen e src op hc high
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  obtain_dep ⟨v,ch,read⟩ := average_state ez hw' small hc' high' name lst all pay
  exact ⟨v,ch,fun x hx => (read _ ((image_member_l e inj full).mpr hx)).trans
    (fibre_positive Z od oc pr gen e inj src op small hc high nt enum onto view row x)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
