import Formalizations.UniversalNull.PrincipalAgreement
import Formalizations.UniversalNull.FloorHit
import Formalizations.UniversalNull.ChangedReopening

/-! Use one reopened algebra for all charges on the original Boolean algebra. Both names agree along its actual column map. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)

open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
open Samples.Average
open Samples.Disintegration
variable (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)
variable (op : OrderedOpens_d M H z)
    (alg : BooleanZF.Boolean_d pairs D V z) (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z D V z h)
    (old : BooleanZF.Boolean_d pairs Y L o) (base : BooleanZF.Boolean_d pairs K H z)
    (back : BooleanZF.Bh_d pairs K H z Y L o δ)
    (square : ∀ x y, ent x y j → ∃ v, ent v x δ ∧ ent v y F)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate PricedReopening_d / pricedReopening_m (w K H z D V F I J h g Λ Δ X χ Y L o δ j)
    bound in M using Λ₀ :=
  ⟪(∃ P N O B S, RandomInput.full_sat_l(w,P,N,O) ∧ regular_sat_l(N,O,B,S,z) ∧ BooleanZF.cba_sat_l(B,S,z)) ∧
    ∀ P N O B S, RandomInput.full_sat_l(w,P,N,O) → regular_sat_l(N,O,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    ∃ p ρ, cellPrice_sat_l(w,P,N,B,S,z,p) ∧ inclusion_sat_l(I,J,z,B,S,z,ρ) ∧
      interpretsMasks_sat_l(w,P,N,I,Λ,Δ,ρ) ∧ marginal_sat_l(ρ,g,p) ∧
      ∀ σ, charge_sat_l(w,Y,L,o,σ) →
        ∃ τ f u t, charge_sat_l(w,K,H,z,τ) ∧ composite_sat_l(δ,σ,τ) ∧
          changedInput_sat_l(w,K,H,z,τ,X,N,O,P,B,S,D,V,F,h,ρ,p,f,u,χ,t) ∧
          (∃ a, check_sat_l(P,σ,a) ∧ namedAgreement_sat_l(N,O,P,a,j,u) ∧ namedAgreement_sat_l(N,O,P,a,j,t)) ∧
          ∀ x ∈ D, ∀ U y, entry_sat_l(U,y,δ) → markFloor_sat_l(w,X,x,U) →
            (∃ r, entry_sat_l(y,r,σ) ∧ nonzeroValue_sat_l(r)) →
            (∃ q ∈ N, chargeAt_sat_l(N,O,P,u,x,q)) ∧
            ∀ v, entry_sat_l(v,x,χ) → ∃ q ∈ N, chargeAt_sat_l(N,O,P,t,v,q)⟫

include hw op alg masks qi old base back square onto in
theoremₛ priced_reopening (open' : ChangedReopening_d pairs w K H z D V F I J h g Λ Δ X χ) :
    PricedReopening_d pairs w K H z D V F I J h g Λ Δ X χ Y L o δ j := by
  refine ⟨open'.1,?_⟩
  intro P N O B S rnd reg ba
  obtain_dep ⟨p,ρ,price,ri,rep,margin,all⟩ := open'.2 _ _ _ _ _ rnd reg ba
  refine ⟨p,ρ,price,ri,rep,margin,?_⟩
  intro σ s
  obtain_dep ⟨τ,cost,co⟩ := restrict_charge Z base old back s
  obtain_dep ⟨f,u,t,input⟩ := all _ cost
  have od := rnd.2.2.1
  have hp := rnd.2.1.2.1
  have top := rnd.2.2.2.2
  obtain_dep ⟨a,ca,au⟩ := priced_agreement Z od hp top enum onto co square input.1.2.2.2.2.1
  obtain_dep ⟨b,cb,bt⟩ := priced_agreement Z od hp top enum onto co square input.2.2.1
  obtain rfl := check_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ ca cb
  refine ⟨τ,f,u,t,cost,co,input,⟨a,ca,au,bt⟩,?_⟩
  intro x hx U y uy floor yes
  exact floor_hit Z hw op alg masks qi reg ri cost input hx floor
    ((priced_hit Z back.function co uy).mpr yes)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
