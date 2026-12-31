import Formalizations.UniversalNull.AveragingExchange
import Formalizations.UniversalNull.EarlierChange
import Formalizations.UniversalNull.DoubleAverage
import Formalizations.UniversalNull.InputSwap

/-! Reordering an ordinary input and the coordinate used for the forward average, for any choices of the two probability names. -/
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
variable (first : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
    (act : InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m r₀ χ)
    (act₂ : InputChange_d pairs P D₃ V₃ z Φ₃ Ψ₃ m r₁ χ₂)
    (ey : InputSwap_d pairs D₀ V₀ z Φ₀ Ψ₀ D₃ V₃ Φ₃ Ψ₃ j₃ ρ h)
variable {u₃ : M.Domain}
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z D₀ V₀ z δ₀ X₁ σ v)
    (topAvg : ForwardAverage_d M w I J C D₀ V₀ z K₃ H₃ z D₃ V₃ z δ₁ X₃ u u₃)
    (origin : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ D₀ V₀ z K₃ H₃ D₃ V₃ δ₁ j₃ h₃ X₃ χ₂ v u₂)

include upper act₂ in
theoremₛ last_idle (x y : M.Domain) (xy : ent x y j₃) : ent y y χ₂ := by
  obtain_dep ⟨_,car,_,_,_,_,_,_,_,_,_,_,_,prices,_⟩ := upper
  by_cases eq : x = z
  · subst x
    obtain rfl := prices.2.1.function.1.2 _ _ _ xy prices.2.1.zero
    exact act₂.1.zero
  have hx := (car.1.1 _).mpr ⟨prices.2.1.function.input_mem_of_pairMember xy,eq⟩
  exact act₂.2.1 _ _ ((prices.2.2.2.2.2 _ hx _).mpr xy)

include hw py onto basis lo hi lower upper chart first act act₂ ey avg topAvg origin in
theoremₛ layer_average_exchange : NamedAgreement_d M I J C u₂ h u₃ := by
  have fix := last_idle Z upper act₂
  obtain_dep ⟨ba,car,pt,_,_,_,_,_,_,_,_,_,stage,_,mask,_,_,table⟩ := lo
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,stage₂,cols,_⟩ := hi
  obtain_dep ⟨src,ps,source,_,_,_,_,_,_,_,_,_,old,_,oldMask,_,_,oldTable⟩ := lower
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,nextStage,prices,newMask,_,_,nextTable⟩ := upper
  have base : BooleanStage_d pairs B₀ R₀ := ⟨_,_,_,src,ps.1⟩
  obtain_dep ⟨χ₃,second,comm,_,clopens,_,conj⟩ :=
    earlier_conjugate Z hw py enum onto base old nextStage prices ey.1 ey.2.1 ey.2.2.2.1 chart act act₂ fix
  obtain_dep ⟨v₃,baseAvg,ag⟩ := symmetric_over_actual Z hw py enum onto old source.1 nextStage oldTable
    nextTable prices stage.1 car.2.2.1 car.2.2.2 ey.2.1 ey.1 ey.2.2.2.1 src ps.1 avg
  apply averaging_exchange Z hw py enum onto ⟨_,_,_,ba,car.1⟩ stage pt.1 stage₂ table cols basis mask first
    avg source.1 nextStage prices nextTable second comm clopens topAvg baseAvg origin ey.2.1 ag
    (fun y x p q yx => conj _ _ _ _ (ey.2.2.2.2 _ _ yx))
  intro i hi
  have left := complete_mask Z hw py enum onto old basis oldMask
  have right := complete_mask Z hw py enum onto nextStage basis newMask
  obtain_dep ⟨a,ha,ia⟩ := left.function.2.2 _ hi
  obtain_dep ⟨b,_,ib⟩ := right.function.2.2 _ hi
  obtain_dep ⟨c,_,ac⟩ := prices.2.1.function.2.2 _ ha
  have ab := coincident_masks Z hw py enum onto base old source.1 nextStage basis oldMask newMask ey.1 ia ib
  exact ⟨a,b,c,ia,ib,ac,(ey.2.2.2.1 _ _ _ ab ac).1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
