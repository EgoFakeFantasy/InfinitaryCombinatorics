import Formalizations.UniversalNull.InputSwap
import Formalizations.UniversalNull.PanelSwap
import Formalizations.UniversalNull.SampledLift

/-! Every initial probability name, including a non-strict one, has a lift through an arbitrary pair of full random layers. -/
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
variable {δ' j' : M.Domain}
    (lo : RandomLayer_d zf w P N I₀ J₀ Λ z Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X)
    (hi : RandomLayer_d zf w P N I₀ J₀ Λ z D V z I J C K₂ H₂ D₂ V₂ I₂ J₂ C₂ Φ₂ Ψ₂ F₂ δ j h₂ X₂)
variable {B₀ R₀ H₀ D₀ F₀ Φ₀ Ψ₀ δ₀ j₀ h₁ B₃ R₃ b₃ H₃ K₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃ χ χ₂ : M.Domain}
    (lower : RandomLayer_d zf w P N I₀ J₀ Λ z Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁)
    (upper : RandomLayer_d zf w P N I₀ J₀ Λ z D₀ V₀ z B₃ R₃ b₃ K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃)
    (chart : RealizesChange_d pairs w P U m)

include hw py onto basis lo lower chart in
theoremₛ sampled_exists (ns : NamedCharge_d M w B R b Y L o σ) :
    ∃ r₀ χ u, ent U r₀ Ψ₀ ∧ InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m r₀ χ ∧
      SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u := by
  obtain_dep ⟨_,car,pt,A,T,t,W,S,c,f,E,k,stage,_,mask,inc,Q',table⟩ := lo
  obtain_dep ⟨src,ps,hi,_,_,_,_,_,_,_,_,_,st,rates⟩ := lower
  obtain_dep ⟨r₀,χ,ur,change,_,ready⟩ := priced_change Z hw py st enum onto src ps.1 basis rates hi.1 chart
  obtain_dep ⟨u,lift⟩ := state_lift Z hw py enum onto stage ns (ready _ _ _ stage.1 car.2.2.1) pt.1
  obtain_dep ⟨_,_,target,Q,tab⟩ := rates
  have cuts := all_section_cuts Z hw enum onto st tab
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  exact ⟨r₀,χ,u,ur,change,ns,alg,change.1,target,cuts,A,T,t,W,S,c,f,E,k,Ψ,Φ,Q',F₀,
    stage,table,pt.1,mask,inc,lift⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
