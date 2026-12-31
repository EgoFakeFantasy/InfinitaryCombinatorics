import Formalizations.UniversalNull.DoubleAverage
import Formalizations.UniversalNull.EarlierChange
import Formalizations.UniversalNull.LiftSymmetry

/-! Both lifts and both swaps are arbitrary. The comparison needs no hypothesis of agreement on rectangles or of positivity of the original named charge. -/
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
variable {H₀ D₀ δ₀ j₀ h₁ χ χ₂ χ₃ δ₁ j₃ h₃ K₃ H₃ : M.Domain}
    {B₃ R₃ b₃ A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃ Q₃ X₃ u₃ v₃ : M.Domain}
    (first : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
    (layer₂ : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ I J C K₂ H₂ X₂ C₂ I₂ J₂ D₂ V₂ F₂ h₂ D₀ V₀ z K₃ H₃ D₃ V₃ δ₁ j₃ h₃ X₃ χ₂ u u₂)
    {B₀ R₀ C₀ S₀ F₀ k' Ψ₀ Φ₀ Q₀ G₀ : M.Domain}
    (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₀ H₀ z A₀ T₁ t₀ W₀ C₀ S₀ c₀ G₀ D₀ V₀ F₀ E₀ k' Ψ₀ Φ₀)
    (oldTable : ActualTable_d zf w B₀ R₀ b₀ W₀ t₀ A₀ T₁ D₀ F₀ z V₀ K₀ Q₀ X₁)
    (oldPrices : PriceColumns_d pairs Y L o B₀ R₀ K₀ H₀ z D₀ V₀ F₀ Φ₀ δ₀ j₀)
    (oldMask : MaskColumn_d pairs w P N I₀ Λ B₀ R₀ b₀ t₀ C₀ S₀ D₀ h₁)
    (source : PositivePart_d M D₀ V₀ z B₃ R₃)
    (nextStage : RandomStage_d pairs w P B₃ R₃ b₃ K₃ H₃ z A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃)
    (prices : PriceColumns_d pairs D₀ V₀ z B₃ R₃ K₃ H₃ z D₃ V₃ F₃ Φ₃ δ₁ j₃)
    (nextTable : ActualTable_d zf w B₃ R₃ b₃ W₃ t₃ A₃ T₃ D₃ F₃ z V₃ K₃ Q₃ X₃)
    (newMask : MaskColumn_d pairs w P N I₀ Λ B₃ R₃ b₃ t₃ C₃ S₃ D₃ h₃)
    (chart : RealizesChange_d pairs w P U m)
    (act : InputChange_d pairs P D₀ V₀ z Φ₀ Ψ₀ m r₀ χ)
    (act₂ : InputChange_d pairs P D₃ V₃ z Φ₃ Ψ₃ m r₁ χ₂)
    (track : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D₃ V₃ z Φ₃ Ψ₃ Φ₀ ρ)
    (target : Cbh_d pairs D₃ V₃ z D₃ V₃ z h)
    (change : ∀ x v i, ent x v ρ → ent x i j₃ → ent v i h ∧ ent i v h)
    (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
    (pp : PositivePart_d M D₂ V₂ z I₂ J₂)
    (proj : Projection_d pairs I₂ J₂ I₂ J₂ p)
    (sec : Section_d pairs I₂ J₂ I₂ J₂ p l)
    (onpos : ∀ Y W, M.mem Y I₂ → ent Y W s → ent Y W l)
    (mt : Nmap_d M l u₂ Ω)

include hw py onto bs stage part stage₂ table table₂ cols basis mask mask₂ first layer₂ src pos old oldTable
  oldPrices oldMask source nextStage prices nextTable newMask chart act act₂ track target change path sw flip
  pp proj sec onpos mt in
theoremₛ actual_lift_symmetry : NamedAgreement_d M I₂ J₂ C₂ Ω h u₂ := by
  have base : BooleanStage_d pairs B₀ R₀ := ⟨Y,L,o,src,pos⟩
  have fix (x y) (xy : ent x y j₃) : ent y y χ₂ := by
    by_cases eq : x = z
    · subst x
      obtain rfl := prices.2.1.function.1.2 _ _ _ xy prices.2.1.zero
      exact act₂.1.zero
    have hx := (source.1 _).mpr ⟨prices.2.1.function.input_mem_of_pairMember xy,eq⟩
    exact act₂.2.1 _ _ ((prices.2.2.2.2.2 _ hx _).mpr xy)
  obtain_dep ⟨χ₃,second,comm,idle,clopens,fresh⟩ :=
    earlier_change Z hw py enum onto base old nextStage prices track target change chart act act₂ fix
  have st := stage
  obtain_dep ⟨ord,hb,top,_⟩ := st
  obtain_dep ⟨v,v₃,avg,baseAvg,ag⟩ :=
    double_average Z hw py enum onto old source nextStage oldTable nextTable prices ord hb top
      target track change src pos oldPrices first.1
  obtain ⟨oi,hc,roof⟩ := full_stage_order Z stage part
  obtain_dep ⟨u₃,topAvg⟩ := forward_average Z oi nextStage.2.2.2.2.1 hc roof enum onto layer₂.1
    first.2.1 prices.1.toBh_d (available_section Z hw py nextStage nextTable enum onto oi hc)
  apply lift_symmetry Z hw py enum onto bs stage part stage₂ table table₂ cols basis mask mask₂ first layer₂
    avg source nextStage prices nextTable second comm clopens topAvg baseAvg target ag
    (fun _ _ _ => priced_event Z hw py enum onto old nextStage prices basis oldMask newMask act₂ second)
    (fun _ _ _ _ _ _ => swap_event Z hw py enum onto base old source nextStage prices basis oldMask newMask
      track target change act act₂ fix second comm idle fresh) path sw flip _ pp proj sec onpos mt
  intro γ ν τ φ _ mid input cost margin price output
  exact swap_ground Z hw py enum onto bs stage part stage₂ table table₂ cols path sw flip
    mid input cost margin price output

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
