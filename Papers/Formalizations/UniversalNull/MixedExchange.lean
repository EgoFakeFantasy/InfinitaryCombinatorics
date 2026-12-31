import Formalizations.UniversalNull.LayerAverageExchange

/-! The two coordinates may be changed by different maps. This includes exchanging a common fixed input with a table input. -/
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
variable {m' U' χ' χ₂' r₀' r₁' u' u₂' : M.Domain}
    (chart' : RealizesChange_d pairs w P U' m')
    (first : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
    (second : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ I J C K₂ H₂ X₂ C₂ I₂ J₂ D₂ V₂ F₂ h₂ D₀ V₀ z K₃ H₃ D₃ V₃ δ₁ j₃ h₃ X₃ χ₂ u u₂)
    (act : InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m r₀ χ)
    (act₂ : InputChange_d pairs P D₃ V₃ z Φ₃ Ψ₃ m' r₁ χ₂)
    (ex : InputSwap_d pairs D V z Φ Ψ D₂ V₂ Φ₂ Ψ₂ j g s)
    (ey : InputSwap_d pairs D₀ V₀ z Φ₀ Ψ₀ D₃ V₃ Φ₃ Ψ₃ j₃ ρ h)
    (first' : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ' σ u')
    (second' : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ I J C K₂ H₂ X₂ C₂ I₂ J₂ D₂ V₂ F₂ h₂ D₀ V₀ z K₃ H₃ D₃ V₃ δ₁ j₃ h₃ X₃ χ₂' u' u₂')
    (act' : InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m' r₀' χ')
    (act₂' : InputChange_d pairs P D₃ V₃ z Φ₃ Ψ₃ m r₁' χ₂')

include hw py onto basis lo hi lower upper chart chart' first second act act₂ ex ey first' second' act' act₂' in
theoremₛ mixed_exchange (map : ProjectSection_d pairs I₂ J₂ I₂ J₂ p l)
    (onpos : ∀ x y, M.mem x I₂ → ent x y s → ent x y l)
    (mt : Nmap_d M l u₂' Ω) : NamedAgreement_d M I₂ J₂ C₂ Ω h u₂ := by
  have fixed := last_idle Z upper act₂
  have fixed' := last_idle Z upper act₂'
  obtain_dep ⟨ba,car,pt,_,_,_,_,_,_,_,_,_,stage,_,mask,_,_,table⟩ := lo
  obtain_dep ⟨_,_,pp,_,_,_,_,_,_,_,_,_,stage₂,cols,mask₂,_,_,table₂⟩ := hi
  obtain_dep ⟨src,ps,source,_,_,_,_,_,_,_,_,_,old,oldPrices,oldMask,_,_,oldTable⟩ := lower
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,nextStage,prices,newMask,_,_,nextTable⟩ := upper
  have bs : BooleanStage_d pairs B R := ⟨_,_,_,ba,car.1⟩
  have base : BooleanStage_d pairs B₀ R₀ := ⟨_,_,_,src,ps.1⟩
  obtain_dep ⟨χ₃,hom,comm,idle,cl,fresh⟩ :=
    earlier_change Z hw py enum onto base old nextStage prices ey.1 ey.2.1 ey.2.2.2.1 chart act act₂' fixed'
  obtain_dep ⟨χ₃',hom',comm',idle',cl',fresh'⟩ :=
    earlier_change Z hw py enum onto base old nextStage prices ey.1 ey.2.1 ey.2.2.2.1 chart' act' act₂ fixed
  obtain_dep ⟨v,v₃,avg,baseAvg,ag⟩ :=
    double_average Z hw py enum onto old source.1 nextStage oldTable nextTable prices stage.1 car.2.2.1
      car.2.2.2 ey.2.1 ey.1 ey.2.2.2.1 src ps.1 oldPrices first.1
  obtain ⟨oi,hc,roof⟩ := full_stage_order Z stage pt.1
  have ready := available_section Z hw py nextStage nextTable enum onto oi hc
  obtain_dep ⟨u₃,top⟩ := forward_average Z oi nextStage.2.2.2.2.1 hc roof enum onto second.1
    first.2.1 prices.1.toBh_d ready
  obtain_dep ⟨u₃',top'⟩ := forward_average Z oi nextStage.2.2.2.2.1 hc roof enum onto second'.1
    first'.2.1 prices.1.toBh_d ready
  apply two_lift_symmetry Z hw py enum onto bs stage pt.1 stage₂ table table₂ cols basis mask mask₂
    first second avg source.1 nextStage prices nextTable hom comm cl top baseAvg ey.2.1 ag
    (fun _ _ _ => priced_event Z hw py enum onto old nextStage prices basis oldMask newMask act₂ hom)
    ex.1 ex.2.1 ex.2.2.2.1 _ pp.1 map.1 map.2 onpos first' second' hom' comm' cl' top'
    (fun _ _ _ => priced_event Z hw py enum onto old nextStage prices basis oldMask newMask act₂' hom')
    (fun _ _ _ _ _ _ => mixed_swap_event Z hw py enum onto base old source.1 nextStage prices basis
      oldMask newMask ey.1 ey.2.1 ey.2.2.2.1 act act₂' fixed' hom comm idle fresh
      act' act₂ fixed hom' comm' idle' fresh') mt
  intro γ ν τ φ _ mid input cost margin price output
  exact swap_ground Z hw py enum onto bs stage pt.1 stage₂ table table₂ cols ex.1 ex.2.1 ex.2.2.2.1
    mid input cost margin price output

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
