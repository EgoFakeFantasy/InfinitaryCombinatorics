import Formalizations.UniversalNull.RateThreshold
import Formalizations.UniversalNull.ActedSection
import Formalizations.UniversalNull.ThresholdPair

/-! A changed Radon–Nikodym lift commutes under integration with the following section average, including every base and random mask. -/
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
variable {Q₀ Q₂ : M.Domain}
    (alg : Cba_d pairs D₀ V₀ z₀) (zx : ent z₀ z h₀) (zy : ent z₀ z₀ h₁)
    (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁)
    (xx : M.mem X₂ D) (yb : M.mem Y₁ K) (yy : ent Y₁ y F) (md : Meet_d pairs D V X₂ y d)
    (price : Charge_d pairs w D V z ν) (base : Charge_d pairs w K H z μ)
    (input : SectionIntegral_d pairs w K H z μ X ν)
    {H₂ D₂ V₂ F₂ Φ₂ δ₂ j₂ δ₁ H₃ z₁ K₃ W₂ G₂ G₃ : M.Domain}
    (bk : Cba_d pairs K₂ H₂ z)
    (rk : Forest.Regular_d M I J K₂ H₂ z)
    (pc : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ₂ j₂)
    (pr : Charge_d pairs w K₂ H₂ z τ) (margin : Marginal_d M δ₂ τ ν)
    (wm : ent W₂ d δ₂)

    {B₃ R₃ b₃ A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃ Q₃ X₃ j₃ χ₃ u₃ v₃ x₃ : M.Domain}
    (source : PositivePart_d M D₀ V₀ z₀ B₃ R₃)
    (nextStage : RandomStage_d pairs w P B₃ R₃ b₃ K₃ H₃ z₀ A₃ T₃ t₃ W₃ C₃ S₃ c₃ f₃ D₃ V₃ F₃ E₃ k₃ Ψ₃ Φ₃)
    (prices : PriceColumns_d pairs D₀ V₀ z₀ B₃ R₃ K₃ H₃ z₀ D₃ V₃ F₃ Φ₃ δ₁ j₃)
    (nextTable : ActualTable_d zf w B₃ R₃ b₃ W₃ t₃ A₃ T₃ D₃ F₃ z₀ V₃ K₃ Q₃ X₃)
    (first : Cbh_d pairs D₀ V₀ z₀ D₀ V₀ z₀ χ)
    (second : Cbh_d pairs D₃ V₃ z₀ D₃ V₃ z₀ χ₃)
    (comm : ∀ p q a d, ent p q χ → ent p a j₃ → ent q d j₃ → ent a d χ₃)
    (idle : ∀ U a, ent U a Ψ₃ → ent a a χ₃)
    (topAvg : ForwardAverage_d M w I J C D₀ V₀ z₀ K₃ H₃ z₀ D₃ V₃ z₀ δ₁ X₃ u u₃)
    (baseAvg : ForwardAverage_d M w B R b D₀ V₀ z₀ K₃ H₃ z₀ D₃ V₃ z₀ δ₁ X₃ v v₃)
    (vw : ent W₁ Y₂ δ₁) (wd : ent W₁ d₀ F₃)
    (xy : ent x x₁ χ₃) (mt : Meet_d pairs D₃ V₃ x₁ d₀ x₃)
    (out₀ : TruthDigits_d M w I J C u₃ D₃ K₂ Q₀)
    (out₁ : TruthDigits_d M w B R b v₃ D₃ K Q₂)
    (cut₀ : SwitchedTable_d pairs w D₃ K₂ H₂ z W₂ Q₀ E₀)
    (cut₁ : SwitchedTable_d pairs w D₃ K H z Y₁ Q₂ E₁)
    (est₀ : Expected_d pairs w K₂ H₂ z τ E₀ x r)
    (est₁ : Expected_d pairs w K H z μ E₁ x₃ s)

set_option maxHeartbeats 800000 in
include hw py stage table na ta basis cols ns avg cuts onto part lift nu alg zx zy ix iy xx yb yy md
    price base input bk rk pc pr margin wm
    source nextStage prices nextTable first second comm idle topAvg baseAvg vw wd xy mt out₀ out₁ cut₀ cut₁ est₀ est₁ in
theoremₛ rate_tower : ValueEq_d M r s := by
  have st := stage
  obtain_dep ⟨ord,hb,top,reg,ba,_⟩ := st
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨nu₃,t₀,nt₀,au,code₀⟩ := topAvg
  obtain_dep ⟨nv₃,t₁,nt₁,av,code₁⟩ := baseAvg
  obtain_dep ⟨T₀,tab₀,ds₀⟩ := state_digits Z oi hc hi rk nt₀
  obtain_dep ⟨T₁,tab₁,ds₁⟩ := state_digits Z ord hb top reg nt₁
  have tru := force_digits Z oi hc hi enum onto tab₀ ds₀ nt₀
  have trv := force_digits Z ord hb top enum onto tab₁ ds₁ nt₁
  obtain_dep ⟨G₂,swi⟩ := switched_marks Z hw bk tab₀ (pc.1.function.input_mem_of_pairMember wm)
  obtain_dep ⟨G₃,swo⟩ := switched_marks Z hw ba tab₁ yb
  have hx := second.function.input_mem_of_pairMember xy
  have integral := section_conditional Z hw oi hc hi nt₀ nu₃ out₀ hx (named_section_view Z oi hc hi code₀)
  have left := threshold_means Z hw bk oi rk enum onto hc hi tru nt₀ integral out₀.1 hx swi cut₀ est₀
  obtain_dep ⟨G,act,square⟩ := column_action_map Z alg source prices nextStage first
  obtain_dep ⟨U,law,graph⟩ := acted_section Z hw py alg source prices enum onto nextStage nextTable first
    second comm idle act square (prices.1.function.input_mem_of_pairMember vw) xy wd mt ord hb top nt₁ nv₃
    out₁ (named_section_view Z ord hb top code₁)
  have right := threshold_means Z hw ba ord reg enum onto hb top trv nt₁ law out₁.1 mt.1 swo cut₁ est₁
  have nxt := nextStage
  obtain_dep ⟨onext,_,_,rnext,bnext,_⟩ := nxt
  have sep := separate_payoffs Z hx onext rnext enum onto (actual_realizations Z nextStage nextTable)
  apply threshold_pair Z hw left right (fun n hn => digit_cuts Z hw bnext ⟨n,hn⟩ sep) graph
  intro p q l r s hp pq test ea eb
  exact rate_threshold Z hw py stage table na ta basis cols ns avg cuts enum onto part lift nu alg zx zy
    ix iy xx yb yy md price base input bk rk pc pr margin wm nt₀ nt₁ au av tru trv swi swo prices.1 square
    vw hp pq test ea eb

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
