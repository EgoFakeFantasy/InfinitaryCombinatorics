import Formalizations.UniversalNull.RowFloor

/-! Existence of arbitrarily fine rows and uniform positive lower bounds after shrinking a region. -/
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
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate TableCoverage_d / tableCoverage_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∀ L, CantorMass.clopen_sat_l(w,P,L) → (∃ x, x ∈ L) →
      ∀ d ∈ w, ∃ E O, fineRow_sat_l(w,P,L,d,E,O)) ∧
    ∀ B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' Q X,
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I',J') → actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    rowFloor_sat_l(w,P,z,B,R,D,V,Φ,Ψ,X)⟫
end

theoremₛ table_coverage (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    TableCoverage_d zf := by
  intro w P hw py
  refine ⟨fun _ cl ne _ hd => fine_row Z hw py cl ne hd,?_⟩
  intro B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' Q X stage part table
  exact row_floor Z hw py enum onto stage part table

def tableCoverage : Sentence := ⟨tableCoverage_m,tableCoverage_m_freeClosed⟩

theoremₛ derives_tableCoverage : Derives ZFC tableCoverage := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (tableCoverage_sat_l (ZFC.models_zf_l z) η).mpr (table_coverage z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
