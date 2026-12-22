import Formalizations.UniversalNull.LayerAverageExchange

/-! Formal ZFC rule for switching a forward average and a lift across an arbitrary full random input. -/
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

include hw py onto lower in
theoremₛ layer_average (ord : Cond_order_d M B R B) (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (nt : NamedCharge_d M w B R b Y L o σ) : ∃ v, ForwardAverage_d M w B R b Y L o K₀ H₀ z D₀ V₀ z δ₀ X₁ σ v := by
  obtain_dep ⟨src,_,_,_,_,_,_,_,_,_,_,_,st,cols,_,_,_,tab⟩ := lower
  exact forward_average Z ord st.2.2.2.2.1 hb top enum onto nt src cols.1.toBh_d
    (available_section Z hw py st tab enum onto ord hb)

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))
set_predicate AverageLift_d / averageLift_m () bound in M using Ω₀,Z',Z'.1 :=
  ⟪∀ w P N O I₀ J₀ z g₀ Λ Θ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cellBasis_sat_l(w,P,N,O,I₀,J₀,z,g₀,Λ,Θ) →
    ∀ Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Y,L,o,B₀,R₀,b₀,K₀,H₀,D₀,V₀,B₃,R₃,b₃,Φ₀,Ψ₀,F₀,δ₀,j₀,h₁,X₁) →
    (∀ B R b σ, cond_order_sat_l(B,R,B) → b ∈ B → (∀ p ∈ B, entry_sat_l(p,b,R)) →
      namedCharge_sat_l(w,B,R,b,Y,L,o,σ) → ∃ v, forwardAverage_sat_l(w,B,R,b,Y,L,o,K₀,H₀,z,D₀,V₀,z,δ₀,X₁,σ,v)) ∧
    ∀ K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,D₀,V₀,z,B₃,R₃,b₃,K₃,H₃,D₃,V₃,I₃,J₃,C₃,Φ₃,Ψ₃,F₃,δ₁,j₃,h₃,X₃) →
    ∀ Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Z₀,L₀,a₀,B,R,b,K,H,D,V,I,J,C,Φ,Ψ,F,δ',j',h₀,X) →
    ∀ ρ h U m r₀ χ r₁ χ₂ σ u v u₂ u₃, inputSwap_sat_l(D₀,V₀,z,Φ₀,Ψ₀,D₃,V₃,Φ₃,Ψ₃,j₃,ρ,h) →
      realizesChange_sat_l(w,P,U,m) →
      inputChange_sat_l(P,D₀,V₀,z,Φ₀,Ψ₀,m,r₀,χ) → inputChange_sat_l(P,D₃,V₃,z,Φ₃,Ψ₃,m,r₁,χ₂) →
      sampledLift_sat_l(w,P,N,I₀,J₀,z,g₀,Λ,Θ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,Y,L,o,K₀,H₀,D₀,V₀,δ₀,j₀,h₁,X₁,χ,σ,u) →
      forwardAverage_sat_l(w,B,R,b,Y,L,o,K₀,H₀,z,D₀,V₀,z,δ₀,X₁,σ,v) →
      forwardAverage_sat_l(w,I,J,C,D₀,V₀,z,K₃,H₃,z,D₃,V₃,z,δ₁,X₃,u,u₃) →
      sampledLift_sat_l(w,P,N,I₀,J₀,z,g₀,Λ,Θ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,D₀,V₀,z,K₃,H₃,D₃,V₃,δ₁,j₃,h₃,X₃,χ₂,v,u₂) →
      namedAgreement_sat_l(I,J,C,u₂,h,u₃)⟫
end

include onto in
theoremₛ average_lift : AverageLift_d zf := by
  intro w P N O I₀ J₀ z g₀ Λ Θ hw py basis Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁ lower
  refine ⟨fun _ _ _ _ => layer_average Z hw py enum onto lower,?_⟩
  intro K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃ upper Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X lo
    ρ h U m r₀ χ r₁ χ₂ σ u v u₂ u₃ ey chart act act₂ first avg topAvg origin
  have st := lo
  obtain_dep ⟨_,_,pt,_,_,_,_,_,_,_,_,_,stage,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := random_layer Z hw py enum onto basis alg pt
  exact layer_average_exchange Z hw py enum onto basis lo hi lower upper chart first act act₂ ey avg topAvg origin

def averageLift : Sentence := ⟨averageLift_m,averageLift_m_freeClosed⟩

theoremₛ derives_averageLift : Derives ZFC averageLift := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (averageLift_sat_l (ZFC.models_zf_l z) η).mpr (average_lift z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
