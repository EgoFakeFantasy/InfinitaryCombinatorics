import Formalizations.UniversalNull.PanelAgreement
import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.OpenPart
import Formalizations.UniversalNull.ActualLive

/-! Lift the scalar interchange law to an arbitrary forcing name. Evaluate both orders of integration on the same ground panel. -/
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
    (ord : Cond_order_d M N O N) (hb : M.mem a N) (top : ∀ p, M.mem p N → ent p a O)
    (nt : NamedCharge_d M w N O a K H z τ)
    (nu : NamedCharge_d M w N O a D V z u)
    (nv : NamedCharge_d M w N O a K₂ H₂ z v)
    (nt₂ : NamedCharge_d M w N O a D₂ V₂ z u₂)
    (sect : SectionView Z ord w a K H z X τ u)
    (pull : NamedCompositeView Z (D := N) (V := O) a u δ v)
    (sect₂ : SectionView Z ord w a K₂ H₂ z X₂ v u₂)
    (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)

include hw stage table onto in
theoremₛ all_section_cuts :
    ∀ y, M.mem y D → ∀ n, M.mem n w → ∃ U, DigitCuts_d pairs w K H z X y n U := by
  have real := actual_realizations Z stage table
  obtain_dep ⟨ob,_,_,base,ba,_⟩ := stage
  intro y hy n hn
  exact digit_cuts Z hw ba ⟨n,hn⟩ (separate_payoffs Z hy ob base enum onto real)

include hw onto stage stage₂ table table₂ cols ord hb top nt nu nv nt₂ sect pull sect₂ sw in
theoremₛ swap_by_panels
    (symmetric : ∀ γ, Charge_d pairs w K H z γ → ∃ σ α φ,
      Charge_d pairs w D V z σ ∧ SectionIntegral_d pairs w K H z γ X σ ∧
      Charge_d pairs w K₂ H₂ z α ∧ Marginal_d M δ α σ ∧
      Charge_d pairs w D₂ V₂ z φ ∧ SectionIntegral_d pairs w K₂ H₂ z α X₂ φ ∧
      Marginal_d M s φ φ) :
    NamedAgreement_d M N O a u₂ s u₂ := by
  obtain_dep ⟨A',E',c',fam,empty,read,alg⟩ := ropen_completion_l zf ord
  have reg : Forest.Regular_d M N O A' E' c' := ⟨fam,empty,read⟩
  have cuts := all_section_cuts Z hw enum onto stage table
  have cuts₂ := all_section_cuts Z hw enum onto stage₂ table₂
  apply panel_agreement Z hw alg ord reg enum onto hb top nt₂ nt₂ (fun _ _ xy =>
    ⟨sw.function.input_mem_of_pairMember xy,sw.function.output_mem_of_pairMember xy⟩)
  intro x y xy U _ J' I' H' F' pan tr ultra _
  obtain_dep ⟨γ,base⟩ := evaluate_panel Z hw alg ord reg enum onto hb top nt pan tr ultra
  obtain_dep ⟨σ,α,φ,p₀,q₀,p₁,margin,p₂,q₂,flip⟩ := symmetric γ base.1
  have first := extend_panel Z hw alg ord reg enum onto hb top nt nu pan tr ultra base p₀ sect q₀ cuts
  have second := restrict_panel Z hw alg ord reg enum onto hb top nu nv pan tr ultra first p₁
    cols.1.toBh_d pull margin
  have final := extend_panel Z hw alg ord reg enum onto hb top nv nt₂ pan tr ultra second p₂ sect₂ q₂ cuts₂
  obtain_dep ⟨r,_,xr⟩ := p₂.1.choose_spec.2.2.2 _ (sw.function.input_mem_of_pairMember xy)
  obtain_dep ⟨t',_,yt⟩ := p₂.1.choose_spec.2.2.2 _ (sw.function.output_mem_of_pairMember xy)
  exact ⟨φ,φ,r,t',final,final,xr,yt,flip _ _ _ _ xy xr yt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
