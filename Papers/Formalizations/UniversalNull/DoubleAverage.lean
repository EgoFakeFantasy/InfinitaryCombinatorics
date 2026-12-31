import Formalizations.UniversalNull.SectionFubini
import Formalizations.UniversalNull.SymmetricAverage

/-! For any prescribed swap over a Boolean base construct symmetric two-stage averages. -/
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
variable (ord : Cond_order_d M N O N) (hb : M.mem a N) (top : ∀ p, M.mem p N → ent p a O)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
    (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (oldCols : PriceColumns_d pairs Y L o B R K H z D V F Φ ξ ρ)
    (nt : NamedCharge_d M w N O a Y L o σ)

include hw py onto stage part stage₂ table table₂ cols ord hb top sw path flip src pos in
theoremₛ symmetric_over_actual (avg : ForwardAverage_d M w N O a Y L o K H z D V z ξ X σ u) :
    ∃ u₂, ForwardAverage_d M w N O a D V z K₂ H₂ z D₂ V₂ z δ X₂ u u₂ ∧
      NamedAgreement_d M N O a u₂ s u₂ := by
  have bs : BooleanStage_d pairs B R := ⟨Y,L,o,src,pos⟩
  obtain_dep ⟨_,_,_,_,_,_,available,_⟩ :=
    section_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J b₂ K₂ H₂ A₂ T₂ t₂
      W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ Q X Q₂ X₂ δ j hw py bs stage part stage₂ table table₂ cols
  obtain_dep ⟨u₂,avg₂,ag⟩ := symmetric_average Z hw py enum onto stage stage₂ table table₂ cols ord hb top sw
    (by
      intro γ cost
      obtain_dep ⟨a,v,t,ca,iv,cv,co,ct,it⟩ := available _ cost
      exact ⟨a,v,t,ca,iv,cv,co,ct,it,swap_ground Z hw py enum onto bs stage part stage₂ table table₂ cols
        path sw flip ca iv cv co ct it⟩) avg
  exact ⟨u₂,avg₂,ag⟩

include hw py onto stage part stage₂ table table₂ cols ord hb top sw path flip src pos oldCols nt in
theoremₛ double_average : ∃ u u₂,
    ForwardAverage_d M w N O a Y L o K H z D V z ξ X σ u ∧
    ForwardAverage_d M w N O a D V z K₂ H₂ z D₂ V₂ z δ X₂ u u₂ ∧
    NamedAgreement_d M N O a u₂ s u₂ := by
  obtain_dep ⟨u,avg⟩ := forward_average Z ord stage.2.2.2.2.1 hb top enum onto nt src oldCols.1.toBh_d
    (available_section Z hw py stage table enum onto ord hb)
  obtain_dep ⟨u₂,avg₂,ag⟩ :=
    symmetric_over_actual Z hw py enum onto stage part stage₂ table table₂ cols ord hb top sw path flip src pos avg
  exact ⟨u,u₂,avg,avg₂,ag⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
