import Formalizations.UniversalNull.ActualSquare

/-! Ground data are chosen once, then each random stage is priced independently. All projection squares with the same input change are compatible. -/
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
open BooleanZF Samples Samples.Average Samples.Disintegration Birth Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)

section
variable (L₂ : M.Models ZF)
local_alias "Q₂" => kpair_interpretation_l M (And.left L₂) (KP.exists_pair (ZF.modelsKP L₂))
set_predicate CompatiblePrices_d / compatiblePrices_m () bound in M using Q₂,L₂,L₂.1 :=
  ⟪∀ w P z, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∀ i, ¬ i ∈ z) → (∃ N O I J g Λ Θ, cellBasis_sat_l(w,P,N,O,I,J,z,g,Λ,Θ)) ∧
    ∀ N O I J g Λ Θ, cellBasis_sat_l(w,P,N,O,I,J,z,g,Λ,Θ) →
    ∀ B R b K H A T t W C S c f D V F E k Ψ Φ Y₁ L₁ a₁,
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
      BooleanZF.cba_sat_l(Y₁,L₁,a₁) → positivePart_sat_l(Y₁,L₁,a₁,B,R) →
      (∃ δ j₁ h₁ X₁, ratedInput_sat_l(w,P,N,I,J,Λ,B,R,b,K,H,z,A,T,t,W,C,S,D,V,F,Φ,Y₁,L₁,a₁,δ,j₁,h₁,X₁)) ∧
      ∀ δ j₁ h₁ X₁, ratedInput_sat_l(w,P,N,I,J,Λ,B,R,b,K,H,z,A,T,t,W,C,S,D,V,F,Φ,Y₁,L₁,a₁,δ,j₁,h₁,X₁) →
      ∀ U m, realizesChange_sat_l(w,P,U,m) →
      (∀ I₁ J₁, positivePart_sat_l(D,V,z,I₁,J₁) →
        ∃ r χ, entry_sat_l(U,r,Ψ) ∧ inputChange_sat_l(P,D,V,z,Φ,Ψ,m,r,χ) ∧
          (∀ x y, entry_sat_l(x,y,j₁) → entry_sat_l(y,y,χ)) ∧
          ∀ E₀ V₀ d, cond_order_sat_l(E₀,V₀,E₀) → d ∈ E₀ →
            pricePersists_sat_l(w,K,H,z,D,V,F,I,J,h₁,g,Λ,Θ,X₁,χ,Y₁,L₁,a₁,δ,j₁,E₀,V₀,d)) ∧
      ∀ B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ Y₀ L₀ a₀ δ₀ j₀ h₀ X₀ q Δ m₀ h r₀ χ₀ r₁ χ,
        randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁) →
        BooleanZF.cba_sat_l(Y₀,L₀,a₀) → positivePart_sat_l(Y₀,L₀,a₀,B₀,R₀) →
        ratedInput_sat_l(w,P,N,I,J,Λ,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,K₀,E₀,F₀,Φ₁,Y₀,L₀,a₀,δ₀,j₀,h₀,X₀) →
        projectSection_sat_l(B,R,B₀,R₀,q,Δ) → BooleanZF.cbh_sat_l(Y₀,L₀,a₀,Y₁,L₁,a₁,m₀) →
        (∀ i j, entry_sat_l(i,j,Δ) ↔ i ∈ B₀ ∧ entry_sat_l(i,j,m₀)) →
        inputPath_sat_l(K₀,E₀,z,Φ₁,Ψ₁,D,V,z,Φ,Ψ,Δ,h) →
        inputChange_sat_l(P,K₀,E₀,z,Φ₁,Ψ₁,m,r₀,χ₀) → inputChange_sat_l(P,D,V,z,Φ,Ψ,m,r₁,χ) →
        ∃ L, ratedSquare_sat_l(w,P,N,O,I,J,z,Λ,Θ,K₃,H₀,z,K₀,E₀,X₀,h₀,χ₀,δ₀,Y₀,K,H,D,V,X₁,h₁,χ,δ,Y₁,m₀,L,h)⟫
end

include onto in
theoremₛ compatible_prices : CompatiblePrices_d zf := by
  intro w P z hw py empty
  refine ⟨cell_basis Z hw py empty,?_⟩
  intro N O I J g Λ Θ basis B R b K H A T t W C S c f D V F E k Ψ Φ Y₁ L₁ a₁ stage dst pos₁
  refine ⟨stage_pricing Z hw py stage enum onto dst pos₁ basis,?_⟩
  intro δ j₁ h₁ X₁ rates U m chart
  refine ⟨fun _ _ hi => priced_change Z hw py stage enum onto dst pos₁ basis rates hi chart,?_⟩
  intro B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ Y₀ L₀ a₀ δ₀ j₀ h₀ X₀ q Δ m₀ h r₀ χ₀ r₁ χ
    old src pos rates₀ leg move cut path act₀ act
  exact actual_square Z hw py stage old enum onto path src pos leg move cut basis rates₀ rates chart act₀ act

def compatiblePrices : Sentence := ⟨compatiblePrices_m,compatiblePrices_m_freeClosed⟩

theoremₛ derives_compatiblePrices : Derives ZFC compatiblePrices := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (compatiblePrices_sat_l (ZFC.models_zf_l z) η).mpr (compatible_prices z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
