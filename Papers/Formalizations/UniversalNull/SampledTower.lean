import Formalizations.UniversalNull.SampledLift
import Formalizations.UniversalNull.RateTower

/-! Tower law for a lifted conditional probability followed by a free random input. Both observations are taken against the same underlying charge and arbitrary rectangular masks. -/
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

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
open Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable {I₀ J₀ h₀ D₀ H₀ δ₀ F₀ h₁ χ j₀ x₁ : M.Domain}

section
variable (Z₀ : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z₀) (KP.exists_pair (ZF.modelsKP Z₀))
set_predicate SampledTower_d / sampledTower_m () bound in M using Ω₀,Z₀,Z₀.1 :=
  ⟪∀ w P z, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    ∀ N O I₀ J₀ g Λ Δ, cellBasis_sat_l(w,P,N,O,I₀,J₀,z,g,Λ,Δ) →
    ∀ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u,
    sampledLift_sat_l(w,P,N,I₀,J₀,z,g,Λ,Δ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,Y,L,o,K₀,H₀,D₀,V₀,δ₀,j₀,h₁,X₁,χ,σ,u) →
    ∀ v, forwardAverage_sat_l(w,B,R,b,Y,L,o,K₀,H₀,z,D₀,V₀,z,δ₀,X₁,σ,v) →
    ∀ μ ν, charge_sat_l(w,D,V,z,ν) → charge_sat_l(w,K,H,z,μ) → sectionIntegral_sat_l(w,K,H,z,μ,X,ν) →
    ∀ i X₂ Y₂ Y₁ y d, entry_sat_l(i,X₂,h₀) → entry_sat_l(i,Y₂,h₁) → Y₁ ∈ K →
    entry_sat_l(Y₁,y,F) → BooleanZF.meet_sat_d(D,V,X₂,y,d) →
    ∀ K₂ H₂ D₂ V₂ F₂ Φ₂ δ₂ j₂ τ W₂, BooleanZF.cba_sat_l(K₂,H₂,z) → Forest.regular_sat_l(I,J,K₂,H₂,z) →
    priceColumns_sat_l(D,V,z,I,J,K₂,H₂,z,D₂,V₂,F₂,Φ₂,δ₂,j₂) →
    charge_sat_l(w,K₂,H₂,z,τ) → marginal_sat_l(δ₂,τ,ν) → entry_sat_l(W₂,d,δ₂) →
    ∀ B₃ R₃ b₃ K₃ H₃ A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃ δ₁ j₃ Q₃ X₃,
    positivePart_sat_l(D₀,V₀,z,B₃,R₃) →
    randomStage_sat_l(w,P,B₃,R₃,b₃,K₃,H₃,z,A₃,T₃,t₃,W₃,C₃,S₃,c₃,f₃,D₃,V₃,F₃,E₃,k₃,Ψ₃,Φ₃) →
    priceColumns_sat_l(D₀,V₀,z,B₃,R₃,K₃,H₃,z,D₃,V₃,F₃,Φ₃,δ₁,j₃) →
    actualTable_sat_l(w,B₃,R₃,b₃,W₃,t₃,A₃,T₃,D₃,F₃,z,V₃,K₃,Q₃,X₃) →
    ∀ χ₃ u₃ v₃, BooleanZF.cbh_sat_l(D₃,V₃,z,D₃,V₃,z,χ₃) →
    (∀ p q a d, entry_sat_l(p,q,χ) → entry_sat_l(p,a,j₃) → entry_sat_l(q,d,j₃) → entry_sat_l(a,d,χ₃)) →
    (∀ U a, entry_sat_l(U,a,Ψ₃) → entry_sat_l(a,a,χ₃)) →
    forwardAverage_sat_l(w,I,J,C,D₀,V₀,z,K₃,H₃,z,D₃,V₃,z,δ₁,X₃,u,u₃) →
    forwardAverage_sat_l(w,B,R,b,D₀,V₀,z,K₃,H₃,z,D₃,V₃,z,δ₁,X₃,v,v₃) →
    ∀ d₀ x x₁ x₃ r s, entry_sat_l(Y₂,d₀,j₃) → entry_sat_l(x,x₁,χ₃) → BooleanZF.meet_sat_d(D₃,V₃,x₁,d₀,x₃) →
    nameMoment_sat_l(w,I,J,C,K₂,H₂,z,τ,W₂,u₃,D₃,x,r) →
    nameMoment_sat_l(w,B,R,b,K,H,z,μ,Y₁,v₃,D₃,x₃,s) → valueEq_sat_l(r,s)⟫
end

include onto in
theoremₛ sampled_tower : SampledTower_d zf := by
  intro w P z hw py N O I₀ J₀ g Λ Δ basis B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u
    layer v avg μ ν price base input i X₂ Y₂ Y₁ y d ix iy yb yy md K₂ H₂ D₂ V₂ F₂ Φ₂ δ₂ j₂ τ W₂
    bk rk pc pr margin wm B₃ R₃ b₃ K₃ H₃ A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃ δ₁ j₃ Q₃ X₃
    source nextStage prices nextTable χ₃ u₃ v₃ second comm idle topAvg baseAvg d₀ x x₁ x₃ r s jd xy mt lhs rhs
  obtain_dep ⟨ns,alg,first,inc,cuts,A,T,t,W,S,c,f,E,k,Ψ,Φ,Q,F₀,stage,table,part,cols,ii,lift⟩ := layer
  obtain_dep ⟨a,na,ta,_⟩ := actual_charge Z hw py stage table enum onto
  have nu := lift_charge Z hw py enum onto stage ns part lift
  obtain_dep ⟨W₁,vw,wd⟩ := (prices.2.2.2.1 _ _).mp jd
  obtain_dep ⟨Q₀,E₀,out₀,cut₀,est₀⟩ := lhs
  obtain_dep ⟨Q₂,E₁,out₁,cut₁,est₁⟩ := rhs
  exact rate_tower Z hw py stage table na ta basis cols ns avg cuts enum onto part lift nu alg ii.2.1 inc.2.1
    ix iy (ii.1.1.output_mem_of_pairMember ix) yb yy md price base input bk rk pc pr margin wm source
    nextStage prices nextTable first second comm idle topAvg baseAvg vw wd xy mt out₀ out₁ cut₀ cut₁ est₀ est₁

def sampledTower : Sentence := ⟨sampledTower_m,sampledTower_m_freeClosed⟩

theoremₛ derives_sampledTower : Derives ZFC sampledTower := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sampledTower_sat_l (ZFC.models_zf_l z) η).mpr (sampled_tower z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
