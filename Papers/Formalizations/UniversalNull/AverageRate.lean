import Formalizations.UniversalNull.FlatMoment
import Formalizations.UniversalNull.BalancedPair
import Formalizations.UniversalNull.ForwardAverage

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
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω) (gb : Ω b)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l (stage.1) Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable (ι : M.Domain → (Ext).Domain)
    {A' T' P' a' K' H' z' g' : (Ext).Domain}
    (vals : FactorValue Z B R b A T t Ω ι A' T' P')
    {D₀ H₀ z₀ δ₀ F₀ J₀ I₀ V₂ : M.Domain}
    (ns : NamedCharge_d M w B R b Y L o σ)
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z₀ D₀ V₀ z₀ δ₀ X₁ σ v)
    (cuts : ∀ x, M.mem x D₀ → ∀ n, M.mem n w → ∃ J, DigitCuts_d pairs w K₀ H₀ z₀ X₁ x n J)
    {σ' τ' f' v₀' r' s' : (Ext).Domain}
    (sv : Qval_d M B R B Ω σ σ') (vv : Qval_d M B R B Ω v v₀')
    (price : Charge_d tar (ι w) (ι K₀) (ι H₀) (ι z₀) τ')
    (comp : Composite_d Ext (ι δ₀) σ' τ')
    (pf : Charge_d tar (ι w) (ι D₀) (ι V₀) (ι z₀) f')
    (int : SectionIntegral_d tar (ι w) (ι K₀) (ι H₀) (ι z₀) τ' (ι X₁) f')

include hw in
theoremₛ expected_eq (est : Expected_d pairs w B S z σ T x r)
    (hs : UnitReal_d pairs w s) (eq : ValueEq_d M s r) :
    Expected_d pairs w B S z σ T x s := by
  obtain_dep ⟨hr,J,I,H,F,f,v,pan,tr,ultra,lim,col,mv,rv⟩ := est
  exact ⟨hs,J,I,H,F,f,v,pan,tr,ultra,lim,col,mv,
    eq_chain Z hw hs hr (mean_real Z hw tr col.1 mv) eq rv⟩

include hw py gen gb stage vals ns avg cuts sv vv price comp pf int in
theoremₛ average_rate (hx : M.mem x D₀)
    (xr : Entry_d Ext (ι x) r' f') (xs : Entry_d Ext (ι x) s' v₀') : ValueEq_d Ext s' r' := by
  obtain_dep ⟨_,nat,_⟩ := factor_random Z hw py gen gb stage ι vals
  have st := stage
  obtain_dep ⟨od,hb,top,_⟩ := st
  obtain_dep ⟨chk,inj,full,_⟩ := vals
  obtain_dep ⟨nv,t₁,nt,ag,named⟩ := avg
  obtain_dep ⟨a,va⟩ := name_value_l (R := R) (z := B) (U := Ω) nt.1
  have pa := read_charge Z od gen hb top ι chk nt va
  have ps := read_charge Z od gen hb top ι chk ns sv
  have link := read_agreement Z od hb top ag Ω gen ι chk inj full _ _ va sv
  have view := named_section_view Z od hb top named Ω gen ι chk inj full _ _ va vv
  refine integral_reprice ez nat pa price ?_ ?_ view int xs xr
  · intro x r s xa xt
    obtain_dep ⟨y,xy,ys⟩ := (comp _ _).mp xt
    obtain_dep ⟨u,yu,ru⟩ := link _ _ _ xy xa
    exact ps.1.choose_spec.2.1.2 _ _ _ yu ys ▸ ru
  intro n hn
  obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨J,cj⟩ := cuts _ hx _ hm
  exact ⟨ι J,checked_digit_cuts Z ez ι inj full cj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
