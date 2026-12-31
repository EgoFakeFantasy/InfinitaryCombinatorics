import Formalizations.UniversalNull.PartMoment
import Formalizations.UniversalNull.BoxMean

/-! Average the distinguished coordinate after lifting. On a masked test this lowers to a moment of the double average. -/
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
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z D₀ V₀ z δ₀ X₁ σ v)
    (source : PositivePart_d M D₀ V₀ z B₃ R₃)
    (nextStage : RandomStage_d pairs w P B₃ R₃ b₃ K₃ H₃ z A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃)
    (prices : PriceColumns_d pairs D₀ V₀ z B₃ R₃ K₃ H₃ z D₃ V₃ F₃ Φ₃ δ₁ j₃)
    (nextTable : ActualTable_d zf w B₃ R₃ b₃ W₃ t₃ A₃ T₃ D₃ F₃ z V₃ K₃ Q₃ X₃)
    (second : Cbh_d pairs D₃ V₃ z D₃ V₃ z χ₃)
    (comm : ∀ p q a d, ent p q χ → ent p a j₃ → ent q d j₃ → ent a d χ₃)
    (idle : ∀ U a, ent U a Ψ₃ → ent a a χ₃)
    (topAvg : ForwardAverage_d M w I J C D₀ V₀ z K₃ H₃ z D₃ V₃ z δ₁ X₃ u u₃)
    (baseAvg : ForwardAverage_d M w B R b D₀ V₀ z K₃ H₃ z D₃ V₃ z δ₁ X₃ v v₃)
    (pr : Charge_d pairs w K H z γ) (mid : Charge_d pairs w D V z ν)
    (input : SectionIntegral_d pairs w K H z γ X ν)
    (read : PartRead Z w I J C u₃ D₃ D T₀)
variable {a' b' x' : M.Domain}

include hw py onto stage part stage₂ cols basis first avg source nextStage prices nextTable second comm idle
  topAvg baseAvg pr mid input read in
theoremₛ averaged_moment (ia : ent i a h₀) (ia' : ent i a' h₁) (ub : ent U b' F)
    (mp : Meet_d pairs D V a b' p) (al : ent a' l j₃)
    (tl : ent x x' χ₃) (me : Meet_d pairs D₃ V₃ x' l e)
    (est : MaskMean_d pairs w D₃ D V z ν T₀ x p r) :
    NameMoment_d pairs w B R b K H z γ U v₃ D₃ e r := by
  have st := stage
  have st' := stage₂
  have st'' := nextStage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,ba,_⟩ := st'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩ := st''
  obtain_dep ⟨τ,cost,co⟩ := restrict_charge Z ba.toBoolean_d alg.toBoolean_d cols.1.toBh_d mid
  have margin : Marginal_d M δ τ ν := by
    intro a b r s ab ar bs'
    obtain rfl := cost.1.choose_spec.2.1.2 _ _ _ ar ((co _ _).mpr ⟨b,ab,bs'⟩)
    exact same_digit_value Z (mid.2.1 _ _ bs').1
  obtain_dep ⟨t,_,pt⟩ := cols.2.1.function.2.2 _ mp.1
  obtain_dep ⟨W',wp,_⟩ := (cols.2.2.2.1 _ _).mp pt
  have one := part_moment Z hw enum onto stage part stage₂ cols topAvg.1 read cost mid margin dst
    (second.function.input_mem_of_pairMember tl) wp est
  exact lower_moment Z hw py enum onto stage stage₂ cols basis first avg source nextStage prices nextTable
    second comm idle topAvg baseAvg pr mid input cost margin ia ia' ub mp wp al tl me one

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
