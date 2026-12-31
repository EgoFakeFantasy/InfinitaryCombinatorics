import Formalizations.UniversalNull.PartAverage
import Formalizations.UniversalNull.RateIdentity

/-! A single threshold comparison for commuting a changed lift with the next section average. -/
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
    (nt₀ : NamedCharge_d M w I J C K₃ H₃ z₁ t₀)
    (nt₁ : NamedCharge_d M w B R b K₃ H₃ z₁ t₁)
    (au : NamedAgreement_d M I J C t₀ δ₁ u)
    (av : NamedAgreement_d M B R b t₁ δ₁ v)
    (tru : TruthDigits_d M w I J C t₀ K₃ K₂ T₀)
    (trv : TruthDigits_d M w B R b t₁ K₃ K T₁)
    (swi : SwitchedTable_d pairs w K₃ K₂ H₂ z W₂ T₀ G₂)
    (swo : SwitchedTable_d pairs w K₃ K H z Y₁ T₁ G₃)
    (low : Cba_d pairs K₃ H₃ z₁) (link : Cbh_d pairs K₃ H₃ z₁ D₀ V₀ z₀ δ₁)
    (map : ∀ p q, ent p q G → ∃ m n, ent p m δ₁ ∧ ent q n δ₁ ∧ ent m n χ)
    (vw : ent W₁ Y₂ δ₁)

include hw py stage table na ta basis cols ns avg cuts onto part lift nu alg zx zy ix iy xx yb yy md
    price base input bk rk pc pr margin wm nt₀ nt₁ au av tru trv swi swo link map vw in
theoremₛ rate_threshold (hp : M.mem p K₃) (pq : ent p q G) (mt : Meet_d pairs K₃ H₃ q W₁ l)
    (left : Expected_d pairs w K₂ H₂ z τ G₂ p r)
    (right : Expected_d pairs w K H z μ G₃ l s) : ValueEq_d M r s := by
  have st := stage
  obtain_dep ⟨od,hb,top,reg,ba,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := st
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨x,x₁,px,qx,xv⟩ := map _ _ pq
  have hx := link.function.output_mem_of_pairMember px
  have hx₁ := link.function.output_mem_of_pairMember qx
  obtain_dep ⟨d₁,hd₁,ld⟩ := link.function.2.2 _ mt.1
  have mask := link.meet _ _ _ _ _ _ qx vw ld mt
  obtain_dep ⟨U,partRead⟩ := part_digits Z big part oi hc hi nu enum onto
  obtain_dep ⟨X₀,sw⟩ := switched_marks Z hw big partRead.1 md.1
  have first := part_average Z hw big part rk pc bk oi hc hi enum onto nt₀ nu au tru partRead
    hp hx px swi wm sw pr price margin left
  obtain_dep ⟨Q₀,tq,ds⟩ := state_digits Z od hb top reg avg.1
  have tv := force_digits Z od hb top enum onto tq ds avg.1
  obtain_dep ⟨Q₂,sq⟩ := switched_marks Z hw ba tq yb
  have moved := rate_identity Z hw py stage table na ta basis cols ns avg cuts enum onto part lift nu
    partRead hx sw alg zx zy ix iy xv hx₁ mask xx yb yy md tv sq price input first
  have same := marks_from_cross Z mt.1 od reg enum onto hb top nt₁ avg.1 trv tv hd₁
    (cross_along Z od hb top avg.1 av ld)
  obtain_dep ⟨hs,J',I',H',F',f,s',pan,tr,ultra,lim,col,ms,eq⟩ := right
  obtain_dep ⟨g,cg⟩ := column_exists Z enum onto od hw reg ba tq hd₁
    (truth_realizations Z od reg hb top tv avg.1) pan
  obtain_dep ⟨h,cut⟩ := restrict_votes Z hw cg.1 F' Y₁
  obtain_dep ⟨v',mv⟩ := mean_exists Z hw tr cut.1
  have sv := matched_mean Z hw reg trv.1 mt.1 swo same pan tr ultra col cg cut (fun _ _ => Iff.rfl) ms mv
  have hval : Expected_d pairs w K H z μ Q₂ d₁ s :=
    ⟨hs,J',I',H',F',h,v',pan,tr,ultra,lim,switched_column Z tq hd₁ sq pan cg cut,mv,
     value_agreement Z hs (mean_real Z hw tr col.1 ms) (mean_real Z hw tr cut.1 mv) eq sv hw⟩
  have apart := switched_separate Z hw ba tq hd₁ sq (separate_charge Z hd₁ od reg enum onto hb top avg.1 tv)
  exact expected_unique Z hw base (fun n hn => digit_cuts Z hw ba ⟨n,hn⟩ apart) moved hval

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
