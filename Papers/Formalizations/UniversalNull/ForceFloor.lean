import Formalizations.UniversalNull.FloorHit
import Formalizations.UniversalNull.ForceChange
import Formalizations.UniversalNull.CheckedFloor

/-! The same lower-bound witnesses work after arbitrary further forcing and for all newly chosen charges. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average Samples.Mesh Birth
open YesMetaZFC.SetTheory.InnerModel
open BooleanZF RandomInput
variable (base : Forest.Regular_d M B R K H z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (masks : BooleanZF.Cba_d pairs I J z)
    (qi : Inclusion_d pairs I J z D V z h)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate PaysFloor_d / paysFloor_m (w K H z D V I J h T x L) bound in M using Λ :=
  ⟪∀ N O b B S F ρ g f u χ t σ, regular_sat_l(N,O,B,S,z) →
    inclusion_sat_l(I,J,z,B,S,z,ρ) → charge_sat_l(w,K,H,z,σ) →
    changedInput_sat_l(w,K,H,z,σ,T,N,O,b,B,S,D,V,F,h,ρ,g,f,u,χ,t) →
    (∃ r, entry_sat_l(L,r,σ) ∧ nonzeroValue_sat_l(r)) →
    (∃ p ∈ N, chargeAt_sat_l(N,O,b,u,x,p)) ∧
      ∀ v, entry_sat_l(v,x,χ) → ∃ p ∈ N, chargeAt_sat_l(N,O,b,t,v,p)⟫

attribute [local simp] ck_force_at_closed_l

variable (M : Structure.{u}) in
set_predicate ForcedFloors_d / forcedFloors_m (w K H z D V I J h T) in M :=
  ⟪∀ x ∈ D, ∀ L, markFloor_sat_l(w,T,x,L) →
    ∀ E S c, cond_order_sat_l(E,S,E) → c ∈ E →
    checkedRow_sat_l[⟨paysFloor_m,paysFloor_m_freeClosed⟩]
      (rowₛ[w,K,H,z,D,V,I,J,h,T,x,L],E,S,c)⟫

include Z hw base alg masks qi onto in
theoremₛ force_floor (T : M.Domain) : ForcedFloors_d M w K H z D V I J h T := by
  intro x hx L low E S c od hc
  apply force_checked_row Z od hc enum onto paysFloor_m_freeClosed
  intro Ω gs e inj full η eq
  have zz := preserves_zfc_l od Z gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  apply (paysFloor_sat_l (ip zz) (ZFC.models_zf_l zz) zz.1 η).mpr
  rcases η with ⟨v,free⟩
  dsimp only at eq ⊢
  subst v
  intro N O b B S F ρ g f u χ t σ new ri cost input paid
  exact floor_hit zz nat (checked_opens Z zz e inj full base)
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full alg))
    ((boolean_iff zz).mp (transfer_finite_boolean Z zz e inj full masks))
    (transfer_inclusion Z zz e inj full qi) new ri cost input
    ((image_member_l e inj full).mpr hx) (checked_floor Z zz e inj full low) paid

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
