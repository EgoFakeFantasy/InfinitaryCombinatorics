import Formalizations.UniversalNull.CoincidentColumns
import Formalizations.UniversalNull.DoubleMasks

/-! Swapping the independent inputs exchanges the masks and fixes the full ground regular open. -/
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
variable {k₀ : M.Domain}

include hw py onto bs stage part stage₂ cols basis mask mask₂ path sw flip in
theoremₛ swap_boxes (box : MaskBox_d pairs D V h₀ F D₂ V₂ h₂ j i k₀ U d) :
    ∃ d', ent d d' s ∧ MaskBox_d pairs D V h₀ F D₂ V₂ h₂ j k₀ i U d' := by
  obtain_dep ⟨x,y,p,v,t,ix,uy,m,kv,pt,mt⟩ := box
  have left := complete_mask Z hw py enum onto stage basis mask
  have right := complete_mask Z hw py enum onto stage₂ basis mask₂
  have move := cols.2.1
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,emb,_⟩ := st
  obtain_dep ⟨a,ha,ka⟩ := left.function.2.2 _ (right.function.input_mem_of_pairMember kv)
  obtain_dep ⟨b,_,ib⟩ := right.function.2.2 _ (left.function.input_mem_of_pairMember ix)
  obtain_dep ⟨A,_,aa⟩ := move.function.2.2 _ ha
  obtain_dep ⟨X,_,xx⟩ := move.function.2.2 _ (left.function.output_mem_of_pairMember ix)
  obtain_dep ⟨Y,_,yy⟩ := move.function.2.2 _ (emb.1.function.output_mem_of_pairMember uy)
  obtain_dep ⟨q,mq⟩ := alg.meet _ _ ha (emb.1.function.output_mem_of_pairMember uy)
  obtain_dep ⟨l,_,ql⟩ := move.function.2.2 _ mq.1
  obtain_dep ⟨r,_,tr⟩ := sw.function.2.2 _ (move.function.output_mem_of_pairMember pt)
  obtain_dep ⟨d',hd',dd⟩ := sw.function.2.2 _ mt.1
  have transport := fun {i x v} (ix : ent i x h₀) (iv : ent i v h₂) =>
    coincident_masks Z hw py enum onto bs stage part stage₂ basis mask mask₂ path ix iv
  have va := (flip _ _ _ (transport ka kv) aa).1
  have xb := (flip _ _ _ (transport ix ib) xx).2
  have fixed := (flip _ _ _ (coincident_columns Z bs stage part cols path uy yy) yy).1
  have mr := sw.meet _ _ _ _ _ _ xb fixed tr (move.meet _ _ _ _ _ _ xx yy pt m)
  have ml := move.meet _ _ _ _ _ _ aa yy ql mq
  have out := sw.meet _ _ _ _ _ _ va tr dd mt
  refine ⟨_,dd,a,y,q,b,l,ka,uy,mq,ib,ql,hd',?_⟩
  intro c hc
  rw [out.2 _ hc,mr.2 _ hc,ml.2 _ hc]
  exact and_left_comm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
