import Formalizations.UniversalNull.AveragedMoment
import Formalizations.UniversalNull.LiftSymmetry
import Formalizations.UniversalNull.SingleComparison

/-! Lifting a forward average agrees with averaging the lifted state after the distinguished input is moved past the new one. -/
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
    (origin : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ D₀ V₀ z K₃ H₃ D₃ V₃ δ₁ j₃ h₃ X₃ χ₂ v u₂)
    (target : Cbh_d pairs D₃ V₃ z D₃ V₃ z h)
    (ag : NamedAgreement_d M B R b v₃ h v₃)
    (conj : ∀ y x p q, ent y x h → ent y p χ₂ → ent x q χ₃ → ent p q h)
    (send : ∀ i, M.mem i I₀ → ∃ a b c, ent i a h₁ ∧ ent i b h₃ ∧ ent a c j₃ ∧ ent b c h)

include hw py onto bs stage part stage₂ table cols basis mask first avg source nextStage prices nextTable
  second comm idle topAvg baseAvg origin target ag conj send in
theoremₛ averaging_exchange : NamedAgreement_d M I J C u₂ h u₃ := by
  have st := stage
  obtain_dep ⟨ord,hb,roof,reg,ba,_,_,_,_,_,_,_,_,_,_,_,_,emb,_⟩ := st
  have left := complete_mask Z hw py enum onto stage basis mask
  have nu := sampled_charge Z hw py enum onto origin
  have act := origin.2.2.1
  have dst := origin.2.1
  apply single_comparison Z hw py enum onto bs stage part table basis mask topAvg.1 nu target.function
  intro T U tx ty y x yx γ ν pr mid input i W a b p ia wb mp r s mr ms
  obtain_dep ⟨a',b',l,ia',ib',al,bl⟩ := send _ (left.function.input_mem_of_pairMember ia)
  obtain_dep ⟨x',hx',xx⟩ := second.function.2.2 _ (target.function.output_mem_of_pairMember yx)
  obtain_dep ⟨y',hy',yy⟩ := act.function.2.2 _ (target.function.input_mem_of_pairMember yx)
  obtain_dep ⟨d,md⟩ := dst.meet _ _ hy' (target.function.input_mem_of_pairMember bl)
  obtain_dep ⟨e,_,de⟩ := target.function.2.2 _ md.1
  have me := target.meet _ _ _ _ _ _ (conj _ _ _ _ yx yy xx) bl de md
  have one := averaged_moment Z hw py enum onto stage part stage₂ cols basis first avg source nextStage prices
    nextTable second comm idle topAvg baseAvg pr mid input tx ia ia' wb mp al xx me mr
  obtain_dep ⟨V,sw,est⟩ := ms
  have two := lift_moment Z hw py enum onto basis origin baseAvg mid input ia ib'
    (emb.1.function.input_mem_of_pairMember wb) wb mp ty sw yy md est
  have eq := moments_along Z hw enum onto ba ord reg hb roof baseAvg.1 baseAvg.1 ag md.1 me.1 de pr two one
  exact ⟨eq.2,eq.1⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
