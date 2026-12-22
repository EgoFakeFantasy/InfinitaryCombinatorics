import Formalizations.UniversalNull.InputPrices
import Formalizations.UniversalNull.FlatCharge

/-! Choose the charge on the reopened random algebra for the given input, retaining all its masked integrals. -/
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
open Forest Insertion BooleanZF Samples Samples.Pricing Samples.Average Samples.Disintegration Birth RandomInput
variable {Φ Ψ χ Δ Λ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate FactorRate_d / factorRate_m (s σ N O P w K H z D V F I J h g Λ Δ X χ Y L o δ j)
    bound in M using Λ₀ :=
  ⟪charge_sat_l(w,Y,L,o,σ) ∧ namedCharge_sat_l(w,N,O,P,D,V,z,s) ∧
    (∃ a, check_sat_l(P,σ,a) ∧ namedAgreement_sat_l(N,O,P,a,j,s)) ∧
    (∀ x ∈ D, ∀ U y, entry_sat_l(U,y,δ) → markFloor_sat_l(w,X,x,U) →
      (∃ r, entry_sat_l(y,r,σ) ∧ nonzeroValue_sat_l(r)) →
      ∀ v, entry_sat_l(v,x,χ) → ∃ q ∈ N, chargeAt_sat_l(N,O,P,s,v,q)) ∧
    ∃ B S p ρ τ f u, regular_sat_l(N,O,B,S,z) ∧ BooleanZF.cba_sat_l(B,S,z) ∧
      cellPrice_sat_l(w,P,N,B,S,z,p) ∧ inclusion_sat_l(I,J,z,B,S,z,ρ) ∧
      interpretsMasks_sat_l(w,P,N,I,Λ,Δ,ρ) ∧ marginal_sat_l(ρ,g,p) ∧
      charge_sat_l(w,K,H,z,τ) ∧ composite_sat_l(δ,σ,τ) ∧
      changedInput_sat_l(w,K,H,z,τ,X,N,O,P,B,S,D,V,F,h,ρ,p,f,u,χ,s)⟫

theoremₛ factor_rate (new : Full_d pairs w P N O)
    (price : PricedReopening_d pairs w K H z D V F I J h g Λ Δ X χ Y L o δ j)
    (cost : Charge_d pairs w Y L o σ) :
    ∃ s, FactorRate_d pairs s σ N O P w K H z D V F I J h g Λ Δ X χ Y L o δ j := by
  obtain_dep ⟨⟨_,_,_,_,_,_,old,_⟩,ready⟩ := price
  obtain_dep ⟨B,S,z',fam,em,rel,ground⟩ := ropen_completion_l zf new.2.2.1
  have eq := Z.1.eq_of_same_members z' z (fun a => iff_of_false (em a) (old.2.1 a))
  subst z'
  have ro : Regular_d M N O B S z := ⟨fam,em,rel⟩
  obtain_dep ⟨p,ρ,pay,ri,mi,mg,next⟩ := ready _ _ _ _ _ new ro ground
  obtain_dep ⟨τ,f,u,s,ct,co,change,⟨a,ca,_,agree⟩,support⟩ := next _ cost
  exact ⟨s,cost,change.2.1,⟨a,ca,agree⟩,fun x hx i y iy fl yes =>
    (support _ hx _ _ iy fl yes).2,B,S,p,ρ,τ,f,u,ro,ground,pay,ri,mi,mg,ct,co,change⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
