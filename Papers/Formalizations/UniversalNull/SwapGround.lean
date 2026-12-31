import Formalizations.UniversalNull.SwapAgreement
import Formalizations.UniversalNull.InvariantMeans
import Formalizations.UniversalNull.PanelTransport

/-! Fubini for arbitrary finitely additive starting states, including states vanishing on nonempty events. Both orders are averaged on the original, fixed panel. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Samples.Pricing Samples.Average Samples.Mesh Samples.Disintegration Birth
variable {Q₂ X₃ u₂ a₂ Z₁ L₁ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (columns : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    (nt : NamedCharge_d M w B R b K₂ H₂ z u)
    (nu : NamedCharge_d M w B R b D₂ V₂ z u₂)
    (view : NamedCompositeView Z (D := B) (V := R) b a δ u)
    (sect : SectionView Z stage.1 w b K₂ H₂ z X₂ u u₂)
local_alias "extB" => extension_l M zf B R B
local_alias "qv" => Qval_d M B R B
local_alias "exz" => preserves_zfc_l stage.1 Z
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "checkB" => fun Γ (e : M.Domain → (extB Γ).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M B R B Γ s (e x)
variable (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
    (view₂ : NamedCompositeView Z (D := B) (V := R) b u₂ s a₂)
    (other : NamedCharge_d M w B R b D₂ V₂ z a₂)
    (cont : ContinuousName Z stage.1 w b D₂ V₂ u₂)
local_alias "same" => PriceAgreement Z (D := B) (R := R) b u₂ a₂

variable {φ : M.Domain}
    (first : Charge_d pairs w D V z σ)
    (input : SectionIntegral_d pairs w K H z γ X σ)
    (cost : Charge_d pairs w K₂ H₂ z τ)
    (margin : Marginal_d M δ τ σ)
    (second : Charge_d pairs w D₂ V₂ z φ)
    (output : SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ)

include hw py onto bs stage part stage₂ table table₂ columns path sw flip first input cost margin second output in
theoremₛ swap_ground : Marginal_d M s φ φ := by
  have st := stage
  have st' := stage₂
  obtain_dep ⟨ord,hb,top,base,ba,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨ord₂,_,_,reg₂,ba₂,_,_,_,_,_,_,_,_,_,_,_,alg₂,_⟩ := st'
  obtain_dep ⟨a,na,ta,ca⟩ := actual_charge Z hw py stage table enum onto
  obtain_dep ⟨u,nt,view,_⟩ := named_restriction Z ord hb top ba₂.toBoolean_d alg.toBoolean_d
    columns.1.toBh_d na enum onto
  have ct := continuous_pull Z ba₂ ord alg na columns.1 ca view
  obtain_dep ⟨v,nu,sect,cont⟩ := continuous_section Z hw py stage₂ table₂ enum onto ord hb top nt ct
  obtain_dep ⟨a₂,other,view₂,_⟩ := named_restriction Z ord hb top alg₂.toBoolean_d alg₂.toBoolean_d
    sw.toBh_d nu enum onto
  have agree := fun d (hd : M.mem d D₂) => swap_agreement Z hw py enum onto bs stage part stage₂
    table table₂ columns path na ta nt nu view sect sw flip view₂ other cont hd
  obtain_dep ⟨J₀,I₀,L,G,pan,tr,ultra,_,cols⟩ := input
  have mix : ∀ y r, ent y r σ → ∃ f s, Column_d pairs w J₀ G X y f ∧
      Mean_d pairs w L f s ∧ ValueEq_d M r s := by
    intro y r yr
    obtain_dep ⟨f,col,m⟩ := cols y r yr
    have hr := (first.2.1 _ _ yr).1
    exact ⟨f,r,col,m,from_near hr hr (0 : Mesh Z hw) (fun _ => Near.refl _)⟩
  obtain_dep ⟨T₀,truth,mix'⟩ := panel_restrict Z hw ba ord base enum onto hb top na pan tr ultra
    ta first mix nt cost view columns.1.toBh_d margin
  have real := actual_realizations Z stage₂ table₂
  have cuts : ∀ d, M.mem d D₂ → ∀ n, M.mem n w → ∃ W, DigitCuts_d pairs w K₂ H₂ z X₂ d n W :=
    fun d hd n hn => digit_cuts Z hw ba₂ ⟨n,hn⟩ (separate_payoffs Z hd ord₂ reg₂ enum onto real)
  obtain_dep ⟨T₁,out,mix''⟩ := panel_tower Z hw ba ord base enum onto hb top nt pan tr ultra truth
    cost mix' nu second sect output cuts
  exact invariant_means Z hw ord base enum onto hb top nu other pan tr ultra out second mix''
    sw.toBh_d view₂ agree

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
