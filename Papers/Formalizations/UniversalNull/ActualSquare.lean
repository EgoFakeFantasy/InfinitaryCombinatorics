import Formalizations.UniversalNull.RatedInput
import Formalizations.UniversalNull.RatedSquare
import Formalizations.UniversalNull.PanelSwap
import Formalizations.UniversalNull.ChartSquare
import Formalizations.UniversalNull.ColumnSquare

/-! Construct all data needed by natural_lift directly from two random stages over a base arrow. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (path : InputPath_d pairs K₀ E₀ z Φ₁ Ψ₁ D V z Φ Ψ Δ h)
open BooleanZF Samples Samples.Average Samples.Disintegration Birth Prefix Support
variable {χ₀ χ δ₀ L₀ L₁ j₀ j₁ m₀ J₀ I₀ I₁ J₁ Q₀ : M.Domain}
    (src : Cba_d pairs Y₀ L₀ a₀) (pos : PositivePart_d M Y₀ L₀ a₀ B₀ R₀)
    (dst : Cba_d pairs Y₁ L₁ a₁) (pos₁ : PositivePart_d M Y₁ L₁ a₁ B R)
    (leg : ProjectSection_d pairs B R B₀ R₀ q Δ)
    (move : Cbh_d pairs Y₀ L₀ a₀ Y₁ L₁ a₁ m₀)
    (cut : ∀ i j, ent i j Δ ↔ M.mem i B₀ ∧ ent i j m₀)

    {h₀ h₁ : M.Domain}
    (basis : CellBasis_d pairs w P N O I J z g Λ Θ)
    (rates₀ : RatedInput_d zf w P N I J Λ B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ K₀ E₀ F₀ Φ₁ Y₀ L₀ a₀ δ₀ j₀ h₀ X₀)
    (rates : RatedInput_d zf w P N I J Λ B R b K H z A T t W C S D V F Φ Y₁ L₁ a₁ δ j₁ h₁ X₁)
    (chart : RealizesChange_d pairs w P U m)
    (act₀ : InputChange_d pairs P K₀ E₀ z Φ₁ Ψ₁ m r₀ χ₀)
    (act : InputChange_d pairs P D V z Φ Ψ m r₁ χ)

include hw py stage old onto path src pos leg move cut basis rates₀ rates chart act₀ act in
theoremₛ actual_square :
    ∃ L, RatedSquare_d pairs w P N O I J z Λ Θ K₃ H₀ z K₀ E₀ X₀ h₀ χ₀ δ₀ Y₀ K H D V X₁ h₁ χ δ Y₁ m₀ L h := by
  have origin := old
  have target := stage
  obtain_dep ⟨ord₀,_,_,reg₀,ba₀,_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := origin
  obtain_dep ⟨ord,_,_,reg,ba,_⟩ := target
  obtain_dep ⟨L,Y,emb⟩ := cylinder_in_model Z B R B₀ R₀ q K₃ H₀ z K H ord ord₀ leg.1 reg₀ reg ba₀ ba
  obtain_dep ⟨rand,ro,_,_,book,code⟩ := basis
  obtain_dep ⟨cols₀,left,_,Q₀,table₀⟩ := rates₀
  obtain_dep ⟨cols,right,_,Q,table⟩ := rates
  exact ⟨L,rand,ro,book,code,
    future_integrals Z hw py enum onto old stage leg.1 leg.2 path table₀ table emb,
    path.1,first,all_section_cuts Z hw enum onto old table₀,
    fun _ => mask_square Z hw py stage old enum onto path leg.1 leg.2 rand ro book left right,
    fun _ _ => chart_square Z hw py stage old enum onto path src pos chart act₀ act,
    cols₀.1.function,cols.1.function,fun _ _ =>
      column_square Z stage old src pos leg move cut cols₀ cols emb⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
