import Formalizations.UniversalNull.RateCondition
import Formalizations.UniversalNull.SwitchExpectation

/-! Integrating the changed lift over the full random extension reduces a rectangular test to its ground average. -/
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

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    {I₀ J₀ h₀ z₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z₀ g Λ Δ)
    (cols : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)

    {D₀ H₀ δ₀ F₀ h₁ χ j₀ x₁ : M.Domain}
    (ns : NamedCharge_d M w B R b Y L o σ)
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z₀ D₀ V₀ z₀ δ₀ X₁ σ v)
    (cuts : ∀ x, M.mem x D₀ → ∀ n, M.mem n w → ∃ J, DigitCuts_d pairs w K₀ H₀ z₀ X₁ x n J)
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M D V z I J)
    (lift : StateLift_d pairs B R b A T t C S D V z I J σ u w K₀ H₀ z₀ D₀ V₀ F₀ I₀ J₀ h₁ g Λ Δ X₁ χ Y L o δ₀ j₀)
    (nu : NamedCharge_d M w I J C D₀ V₀ z₀ u)
    (partRead : PartRead Z w I J C u D₀ D U)
    (hx : M.mem x D₀)
    (sw : SwitchedTable_d pairs w D₀ D V z d U X₀)
variable {Q₀ Q₂ : M.Domain}
    (alg : Cba_d pairs D₀ V₀ z₀) (zx : ent z₀ z h₀) (zy : ent z₀ z₀ h₁)
    (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁) (xv : ent x x₁ χ) (x₁d : M.mem x₁ D₀)
    (mt : Meet_d pairs D₀ V₀ x₁ Y₂ d₁)
    (xx : M.mem X₂ D) (yb : M.mem Y₁ K) (yy : ent Y₁ y F) (md : Meet_d pairs D V X₂ y d)
    (tv : TruthDigits_d M w B R b v D₀ K Q₀)
    (sq : SwitchedTable_d pairs w D₀ K H z Y₁ Q₀ Q₂)
open Samples.Mesh
variable (price : Charge_d pairs w D V z ν)
    (input : SectionIntegral_d pairs w K H z μ X ν)
    (direct : Expected_d pairs w D V z ν X₀ x r)

include hw py stage table na ta basis cols ns avg cuts onto part lift nu
    partRead hx sw alg zx zy ix iy xv x₁d mt xx yb yy md tv sq price input direct in
theoremₛ rate_identity : Expected_d pairs w K H z μ Q₂ d₁ r := by
  have law := rate_condition Z hw py stage table na ta basis cols ns avg cuts enum onto part lift nu
    partRead hx sw alg zx zy ix iy xv x₁d mt xx yb yy md tv sq
  have st := stage
  obtain_dep ⟨ord,hb,top,reg,ba,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := st
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  have sep := switched_separate Z hw big partRead.1 hx sw
    (part_separate Z big part oi hc hi nu enum onto partRead hx)
  have avail : ∀ n, M.mem n w → ∃ V', DigitCuts_d pairs w D V z X₀ x n V' :=
    fun n hn => digit_cuts Z hw big ⟨n,hn⟩ sep
  obtain_dep ⟨J₀,I₂,H₂,G,pan,tr,ultra,ag,rows⟩ := input
  have mix : ∀ y s, ent y s ν → ∃ f t, Column_d pairs w J₀ G X y f ∧
      Mean_d pairs w H₂ f t ∧ ValueEq_d M s t := by
    intro y s ys
    obtain_dep ⟨f,col,ms⟩ := rows _ _ ys
    exact ⟨f,s,col,ms,same_digit_value Z (price.2.1 _ _ ys).1⟩
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg ba tv.1 mt.1
    (truth_realizations Z ord reg hb top tv avg.1) pan
  obtain_dep ⟨g,cut⟩ := restrict_votes Z hw col.1 G Y₁
  have masked := switched_column Z tv.1 mt.1 sq pan col cut
  obtain_dep ⟨s,ms⟩ := mean_exists Z hw tr masked.1
  have err := conditional_identity Z hw ord reg enum onto hb top ta na pan mix law tr ultra price avail direct masked ms
  refine ⟨direct.1,J₀,I₂,H₂,G,g,s,pan,tr,ultra,?_,masked,ms,err.2,err.1⟩
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra K G
  intro y hy a ya
  obtain_dep ⟨b,_,yb⟩ := ff.2.2 _ hy
  exact ⟨b,lim _ _ yb,ag _ _ _ ya (lim _ _ yb)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
