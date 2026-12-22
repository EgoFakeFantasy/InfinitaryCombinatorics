import Formalizations.UniversalNull.DoubleMasks
import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.ColumnTrace

/-! The two paths agree on the base algebra and send an old random event to the corresponding fresh input. -/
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
variable (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)

include bs stage part cols path in
theoremₛ coincident_columns (uy : ent U y F) (yt : ent y Y j) : ent y Y g := by
  have column := positive_columns Z stage part
  obtain_dep ⟨A',L',o',src,pos⟩ := bs
  obtain_dep ⟨δ',j',prices⟩ := price_columns Z stage src pos
  obtain_dep ⟨_,_,_,reg,_,_,_,_,_,_,_,_,_,_,_,_,_,emb,_,_,_,_,read⟩ := stage
  obtain_dep ⟨p,hp,up⟩ := prices.1.function.2.2 _ (emb.1.function.input_mem_of_pairMember uy)
  by_cases zero : p = o'
  · have cut := price_principal Z src pos reg prices up
    have empty : U = z := by
      apply Z.1.eq_of_same_members
      intro q
      refine iff_of_false (fun hq => ?_) (reg.2.1 q)
      obtain ⟨qb,qp⟩ := (cut _).mp hq
      obtain ⟨hq',nq⟩ := (pos.1 _).mp qb
      exact nq (src.order.antisymm _ _ hq' src.bot_mem (zero ▸ qp) (src.bot_le _ hq'))
    subst U
    obtain rfl := emb.1.function.1.2 _ _ _ uy emb.1.zero
    obtain rfl := cols.2.1.function.1.2 _ _ _ yt cols.2.1.zero
    exact path.1.zero
  have pb := (pos.1 _).mpr ⟨hp,zero⟩
  have py := (prices.2.2.2.2.2 p pb _).mpr ((prices.2.2.2.1 p y).mpr ⟨_,up,uy⟩)
  obtain_dep ⟨x,v,px,xv,yv⟩ := path.2.1 _ _ py
  have ex := column.1.2 _ _ _ px py
  subst x
  have et := cols.2.1.function.1.2 _ _ _ ((cols.2.2.2.2.2 _ (column.output_mem_of_pairMember py) _).mp xv) yt
  exact et ▸ yv

include hw py onto bs stage part stage₂ basis mask mask₂ path in
theoremₛ coincident_masks (ix : ent i x h₀) (iv : ent i v h₂) : ent x v g := by
  obtain_dep ⟨_,proj,sec⟩ := stage_columns_section Z stage bs part
  have left := complete_mask Z hw py enum onto stage basis mask
  have right := complete_mask Z hw py enum onto stage₂ basis mask₂
  obtain_dep ⟨x',v',ix',iv',xv⟩ := mask_square Z hw py stage₂ stage enum onto path proj sec
    basis.1 basis.2.1 basis.2.2.2.2.1 mask mask₂ (left.function.input_mem_of_pairMember ix)
  rw [left.function.1.2 _ _ _ ix' ix,right.function.1.2 _ _ _ iv' iv] at xv
  exact xv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
