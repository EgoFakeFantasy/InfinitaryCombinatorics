import Formalizations.UniversalNull.RandomCut
import Formalizations.UniversalNull.FlatStage
import Formalizations.UniversalNull.RatedInput

/-! A full random extension with its actual section table and a fixed presentation of both positive orders. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
open Support
variable {Z₀ L₀ a' : M.Domain}

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))
set_predicate RandomLayer_d / randomLayer_m (w P N I₀ J₀ Λ z Y L o B R b K H D V I J C Φ Ψ F δ j h₀ X)
    in M using Ω₀,Z',Z'.1 :=
  ⟪BooleanZF.cba_sat_l(Y,L,o) ∧ positiveCarrier_sat_l(Y,L,o,B,R,b) ∧
    positiveCarrier_sat_l(D,V,z,I,J,C) ∧
    ∃ A T t W S c f E k,
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) ∧
      ratedInput_sat_l(w,P,N,I₀,J₀,Λ,B,R,b,K,H,z,A,T,t,W,C,S,D,V,F,Φ,Y,L,o,δ,j,h₀,X)⟫
end

include hw py onto basis in
theoremₛ random_layer (src : Cba_d pairs Y L o) (car : PositiveCarrier_d pairs Y L o B R b) :
    ∃ K H D V I J C Φ Ψ F δ j h₀ X, RandomLayer_d zf w P N I₀ J₀ Λ z Y L o B R b K H D V I J C Φ Ψ F δ j h₀ X := by
  obtain_dep ⟨K,H,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ,st⟩ :=
    random_on_carrier Z hw py enum onto src car basis.2.1.2.1
  obtain_dep ⟨δ,j,h₀,X,rated⟩ := stage_pricing Z hw py st enum onto src car.1 basis
  obtainₛ I,members := ⟪x ∈ D | ¬ x = z⟫
  obtainₛ J,gr,read := ⟪x,y ∈ I | entry_sat_l(x,y,V)⟫ using pairs
  have pos : PositivePart_d M D V z I J := ⟨members,read⟩
  obtain ⟨_,hc,high⟩ := full_stage_order Z st pos
  exact ⟨K,H,D,V,I,J,C,Φ,Ψ,F,δ,j,h₀,X,src,car,⟨pos,gr.1,hc,high⟩,A,T,t,W,S,c,f,E,k,st,rated⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
