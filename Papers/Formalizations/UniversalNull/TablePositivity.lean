import Formalizations.UniversalNull.UniformFloors
import Formalizations.UniversalNull.ForceFloor
import Formalizations.UniversalNull.TableRadonNikodym

/-! Lower bounds in both directions for the very same table supplied by the random input construction. The condition precedes the choice of transformation. The charges can be chosen in any subsequent extension. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Average
open BooleanZF RandomInput

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate TablePositivity_d / tablePositivity_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' Q X,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I',J') → actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    uniformFloors_sat_l(w,P,z,B,R,D,V,Φ,Ψ,X) ∧
    (∀ I J h, BooleanZF.cba_sat_l(I,J,z) → inclusion_sat_l(I,J,z,D,V,z,h) →
      forcedFloors_sat_l(w,K,H,z,D,V,I,J,h,X)) ∧
    ∀ B₁ R₁ b₁ K₁ H₁ o A₁ T₁ t₁ W₁ C₁ S₁ c₁ f₁ D₁ V₁ F₁ E₁ k₁ Ψ₁ Φ₁ Q₁ X₁ q Δ j,
      randomStage_sat_l(w,P,B₁,R₁,b₁,K₁,H₁,o,A₁,T₁,t₁,W₁,C₁,S₁,c₁,f₁,D₁,V₁,F₁,E₁,k₁,Ψ₁,Φ₁) →
      actualTable_sat_l(w,B₁,R₁,b₁,W₁,t₁,A₁,T₁,D₁,F₁,o,V₁,K₁,Q₁,X₁) →
      Insertion.projection_sat_l(B₁,R₁,B,R,q) → section_sat_l(B₁,R₁,B,R,q,Δ) →
      inputPath_sat_l(D,V,z,Φ,Ψ,D₁,V₁,o,Φ₁,Ψ₁,Δ,j) →
      projectedDigits_sat_l(w,X,X₁,j,q)⟫
end

theoremₛ table_positivity (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    TablePositivity_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' Q X hw py stage part table
  have st := stage
  obtain_dep ⟨_,_,_,base,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  refine ⟨uniform_floors Z hw py enum onto stage part table,?_,?_⟩
  · intro I J h masks qi
    exact force_floor Z hw base alg masks qi enum onto X
  intro B₁ R₁ b₁ K₁ H₁ o A₁ T₁ t₁ W₁ C₁ S₁ c₁ f₁ D₁ V₁ F₁ E₁ k₁ Ψ₁ Φ₁ Q₁ X₁ q Δ j
    next tab pr sec path
  exact projected_digits Z hw py enum onto stage next pr sec path table tab

def tablePositivity : Sentence := ⟨tablePositivity_m,tablePositivity_m_freeClosed⟩

theoremₛ derives_tablePositivity : Derives ZFC tablePositivity := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (tablePositivity_sat_l (ZFC.models_zf_l z) η).mpr (table_positivity z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
