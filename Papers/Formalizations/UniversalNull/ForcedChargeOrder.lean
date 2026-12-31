import Formalizations.UniversalNull.ProjectionHit
import Formalizations.UniversalNull.ChargeAgreement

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
variable (alg : BooleanZF.Cba_d pairs A R z) (big : BooleanZF.Cba_d pairs B S o)
    (inc : Inclusion_d pairs A R z B S o h)
    (nt : NamedCharge_d M w D V b A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {K' : (atD Ω).Domain}
    (req : ∀ y, (atD Ω).mem y K' ↔ ∃ d p, ent d p J ∧ Ω p ∧ e d = y)
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "newMem" => (atD Ω).mem
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) (ez).1
variable (guide : Guide_d M D V B S o J) (cross : Crosses_d pairs D V b B S o t h J)
variable (nu : NamedCharge_d M w D V b B S o u)
    (agree : NamedAgreement_d M D V b t h u)
    (keep : GuideView Z D V b B S J u)

include Z od hb top nt onto in
theoremₛ charge_below (hp : M.mem p D) (hq : M.mem q D) (qp : ent q p V)
    (hit : ChargeAt_d M D V b t x p) : ChargeAt_d M D V b t x q := by
  apply (must_hit Z od hb top enum onto nt.1 hq).mpr
  intro Ω gs gq e chk _ _ U vu
  exact (charge_hit_truth Z od gs hb e chk x vu).mp ⟨p,gs.upward _ _ gq hp qp,hit⟩

include Z od hb top nt onto in
theoremₛ hit_nonzero (hp : M.mem p D) (hit : ChargeAt_d M D V b t x p) : x ≠ z := by
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨v,vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨r,xr,n,k,nk,i,ik⟩ := (charge_hit_truth Z od gs hb e chk x vt).mp ⟨p,gp,hit⟩
  exact fun eq => ((read_charge Z od gs hb top e chk nt vt).2.1 _ _ xr).2.1 (congrArg e eq) _ _ nk _ ik

include hw od hb top inc nt onto nu agree in
theoremₛ agreement_at (hp : M.mem p D) (xy : ent x y h) :
    ChargeAt_d M D V b t x p ↔ ChargeAt_d M D V b u y p := by
  constructor
  · intro hit
    apply (must_hit Z od hb top enum onto nu.1 hp).mpr
    intro Ω gs gp e chk inj full U vu
    obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
    exact (agreement_hit_iff Z hw od gs hb top e chk inj full inc nt nu agree vt vu xy).mp
      ((charge_hit_truth Z od gs hb e chk x vt).mp ⟨p,gp,hit⟩)
  intro hit
  apply (must_hit Z od hb top enum onto nt.1 hp).mpr
  intro Ω gs gp e chk inj full T' vt
  obtain_dep ⟨U,vu⟩ := name_value_l (R := V) (z := D) (U := Ω) nu.1
  exact (agreement_hit_iff Z hw od gs hb top e chk inj full inc nt nu agree vt vu xy).mpr
    ((charge_hit_truth Z od gs hb e chk y vu).mp ⟨p,gp,hit⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
