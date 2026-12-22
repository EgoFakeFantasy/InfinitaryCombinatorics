import Formalizations.UniversalNull.FixedProductLeg

/-! The fixed algebra of a relative product is exactly the relative product of the fixed algebra with the fixed second factor, with both naturality equations. -/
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
open Forest Insertion Samples

open Support

variable (D₀ : kpair_convention_l.Interpretation M) in
set_predicate FixedProduct_d / fixedProduct_m () bound in M using D₀ :=
  ⟪∀ w A R z C S c J U A₀ V₀ o₀ P W f I, Formula.satisfies_isOmega_iff(w) →
    readingBase_sat_l(w,P,W,A,R,z,C,S,c,f,J,U,I) → autGroup_sat_l(A,R,J) →
    BooleanZF.cba_sat_l(A₀,V₀,o₀) → positivePart_sat_l(A₀,V₀,o₀,P,W) →
    ∀ P₀ W₀ g₀ L₀ A₁ R₁ z₁ Q N k K₁, cond_order_sat_l(P₀,W₀,P₀) →
    projectSection_sat_l(P,W,P₀,W₀,g₀,L₀) → BooleanZF.cba_sat_l(A₁,R₁,z₁) →
    positivePart_sat_l(A₁,R₁,z₁,Q,N) → projectSection_sat_l(Q,N,P₀,W₀,k,K₁) →
    ∃ f₀ I₁ X T j l B H o E F Ψ h α Φ g β G X₀ T₀ j₀ l₀ A₂ R₂ z₂ Y O Θ h' α₀ δ g' β₀ ρ J' U' Λ μ σ n v,
      projectSection_sat_l(C,S,P₀,W₀,f₀,I₁) ∧ composite_sat_l(f,g₀,f₀) ∧ composite_sat_l(L₀,I,I₁) ∧
      productStage_sat_l(P₀,W₀,A,R,z,C,S,f₀,A₁,R₁,z₁,Q,N,k,X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G) ∧
      productStage_sat_l(P₀,W₀,A₀,V₀,o₀,P,W,g₀,A₁,R₁,z₁,Q,N,k,X₀,T₀,j₀,l₀,A₂,R₂,z₂,Y,O,Θ,h',α₀,δ,g',β₀,ρ) ∧
      tileAction_sat_l(w,X,T,B,H,j,l,J,h,G,g,J',U',Λ) ∧
      projectSection_sat_l(E,F,Y,O,μ,σ) ∧ embedding_sat_l(X,n,A₂,R₂,o,B,H,v,U') ∧
      (∀ y x, entry_sat_l(y,x,σ) ↔ y ∈ Y ∧ entry_sat_l(y,x,v)) ∧
      (∀ x ∈ E, x ∈ U' ↔ ∃ i, entry_sat_l(i,x,σ)) ∧ onPrincipals_sat_l(δ,Φ,I,σ) ∧
      composite_sat_l(ρ,σ,G)⟫

theoremₛ fixed_product (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FixedProduct_d pairs := by
  rintro w A R z C S c J U A₀ V₀ o₀ P W f I hw
    ⟨alg,part,left,hc,top,act,small,sec,full⟩ grp ba basePart
    P₀ W₀ g₀ L₀ A₁ R₁ z₁ Q N k K₁ op₀ ⟨bot,lowerSec⟩ qbase qpos ⟨other,common⟩
  obtain_dep ⟨f₀,I₁,⟨base,entry⟩,comp,inner⟩ := join_sections Z left sec bot lowerSec
  obtain_dep ⟨X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,upper⟩ :=
    product_stage Z base other alg part qbase qpos entry common op₀
  obtain_dep ⟨X₀,T₀,j₀,l₀,A₂,R₂,z₂,Y,O,Θ,h',α₀,δ,g',β₀,ρ,bottom⟩ :=
    product_stage Z bot other ba basePart qbase qpos lowerSec common op₀
  obtain_dep ⟨J',U',Λ,μ,σ,n,v,all⟩ := fixed_product_leg Z hw left alg part qbase qpos sec act hc
    top grp base other full basePart ba bot op₀ entry common comp inner bottom upper enum onto small
  exact ⟨f₀,I₁,X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G,X₀,T₀,j₀,l₀,A₂,R₂,z₂,Y,O,Θ,h',α₀,δ,g',β₀,ρ,
    J',U',Λ,μ,σ,n,v,⟨base,entry⟩,comp,inner,upper,bottom,all⟩

def fixedProduct : Sentence := ⟨fixedProduct_m,fixedProduct_m_freeClosed⟩

theoremₛ derives_fixedProduct : Derives ZFC fixedProduct := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (fixedProduct_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (fixed_product z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
