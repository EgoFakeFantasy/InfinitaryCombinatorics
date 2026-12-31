import Formalizations.UniversalNull.TwoInputsRigid
import Formalizations.UniversalNull.ChartSquare

/-! Conjugation transports even a noninjective chart to the earlier coordinate. It fixes every fresh random event. -/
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
variable {χ χ₂ χ₃ : M.Domain}
    (chart : RealizesChange_d pairs w P U m)
    (act : InputChange_d pairs P D V z Φ Ψ m r₀ χ)
    (act₂ : InputChange_d pairs P D₂ V₂ z Φ₂ Ψ₂ m r₁ χ₂)
    (idle₂ : ∀ x y, ent x y j → ent y y χ₂)

include hw py onto bs stage stage₂ cols path sw flip chart act act₂ idle₂ in
theoremₛ earlier_conjugate :
    ∃ χ₃, Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃ ∧
      (∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d χ₃) ∧
      (∀ p a, ent p a g → ent a a χ₃) ∧ (∀ U a, ent U a Ψ₂ → ent a a χ₃) ∧
      (∀ p q a d, ent p q χ → ent p a g → ent q d g → ent a d χ₂) ∧
      (∀ x y p q, ent x y s → ent y p χ₂ → ent x q χ₃ → ent p q s) := by
  obtain_dep ⟨_,_,_,src,pos⟩ := bs
  have fresh p q a d (pq : ent p q χ) (pa : ent p a g) (qd : ent q d g) : ent a d χ₂ := by
    obtain_dep ⟨u,v,pu,av,uv⟩ := chart_square Z hw py stage₂ stage enum onto path src pos chart act act₂ pa
    obtain rfl := act.1.function.1.2 _ _ _ pu pq
    exact path.1.function.1.2 _ _ _ uv qd ▸ av
  obtain_dep ⟨l,fl,cl⟩ := compose_graph Z sw act₂.1
  have first := compose_complete Z sw act₂.1 cl fl
  obtain_dep ⟨r,fr,cr⟩ := compose_graph Z first sw
  have fix p a (pa : ent p a g) : ent a a r := by
    obtain_dep ⟨b,_,pb⟩ := cols.2.1.function.2.2 _ (path.1.function.input_mem_of_pairMember pa)
    have ab := flip _ _ _ pa pb
    exact (cr _ _).mpr ⟨_,(cl _ _).mpr ⟨_,ab.1,idle₂ _ _ pb⟩,ab.2⟩
  have conjugate x y p q (xy : ent x y s) (yp : ent y p χ₂) (xq : ent x q r) : ent p q s := by
    obtain_dep ⟨u,xu,uq⟩ := (cr _ _).mp xq
    exact fl.1.2 _ _ _ xu ((cl _ _).mpr ⟨_,xy,yp⟩) ▸ uq
  refine ⟨r,compose_complete Z first sw cr fr,?_,fix,?_,fresh,conjugate⟩
  · intro p q a d pq pa qd
    obtain_dep ⟨v,_,pv⟩ := path.1.function.2.2 _ (act.1.function.input_mem_of_pairMember pq)
    obtain_dep ⟨t,_,qt⟩ := path.1.function.2.2 _ (act.1.function.output_mem_of_pairMember pq)
    exact (cr _ _).mpr ⟨_,(cl _ _).mpr ⟨_,(flip _ _ _ pv pa).2,fresh _ _ _ _ pq pv qt⟩,
      (flip _ _ _ qt qd).1⟩
  intro T a ta
  obtain_dep ⟨_,_,pa⟩ := last_clopen Z stage stage₂ path ta
  exact fix _ _ pa

include hw py onto bs stage stage₂ cols path sw flip chart act act₂ idle₂ in
theoremₛ earlier_change :
    ∃ χ₃, Cbh_d pairs D₂ V₂ z D₂ V₂ z χ₃ ∧
      (∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d χ₃) ∧
      (∀ p a, ent p a g → ent a a χ₃) ∧ (∀ U a, ent U a Ψ₂ → ent a a χ₃) ∧
      (∀ p q a d, ent p q χ → ent p a g → ent q d g → ent a d χ₂) := by
  obtain_dep ⟨r,hom,comm,idle,cl,fresh,_⟩ :=
    earlier_conjugate Z hw py enum onto bs stage stage₂ cols path sw flip chart act act₂ idle₂
  exact ⟨r,hom,comm,idle,cl,fresh⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
