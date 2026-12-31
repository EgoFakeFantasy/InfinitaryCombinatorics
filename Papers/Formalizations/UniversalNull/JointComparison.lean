import Formalizations.UniversalNull.JointProbes
import Formalizations.UniversalNull.ContinuousSection
import Formalizations.UniversalNull.ComparisonAgreement
import Formalizations.UniversalNull.JointPositive

/-! A comparison on two successive random inputs. The continuous joint conditional charge, its supporting conditions and all the local probes are constructed here. -/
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
variable (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (balanced : ∀ γ σ τ φ, Charge_d pairs w K H z γ →
      Charge_d pairs w D V z σ → SectionIntegral_d pairs w K H z γ X σ →
      Charge_d pairs w K₂ H₂ z τ → Marginal_d M δ τ σ →
      Charge_d pairs w D₂ V₂ z φ → SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ → Marginal_d M s φ φ)
    (pp : PositivePart_d M D₂ V₂ z I₂ J₂)
    (proj : Projection_d pairs I₂ J₂ I₂ J₂ p)
    (sec : Section_d pairs I₂ J₂ I₂ J₂ p l)
    (onpos : ∀ Y W, M.mem Y I₂ → ent Y W s → ent Y W l)
    (nt : NamedCharge_d M w I₂ J₂ C₂ Y L o σ)
    (mt : Nmap_d M l σ u₂) (fg : fn h Y Y)
    (sub : M.MemberSubset κ D₂) (closed : StableMeets_d pairs D₂ V₂ κ)
    (gen : ∀ A, Old_d pairs D₂ V₂ z A → M.MemberSubset κ A → M.MemberSubset D₂ A)
    (full : ∀ x, Bsup_d pairs D₂ V₂ D₂ x → M.mem x κ)

variable {σ' : M.Domain}
    (nt' : NamedCharge_d M w I₂ J₂ C₂ Y L o σ')
    (mv : Nmap_d M l σ' u₂)
    (tx : PartRead Z w I₂ J₂ C₂ σ Y D₂ T₀)
    (ty : PartRead Z w I₂ J₂ C₂ σ' Y D₂ T₁)

include hw py onto stage part stage₂ table table₂ cols sw balanced pp proj sec onpos nt nt' mv tx ty fg
  sub closed gen full in
theoremₛ joint_comparison_of_reads
    (data : ∀ y x, ent y x h →
      ∀ γ ν τ φ, Charge_d pairs w K H z γ →
      Charge_d pairs w D V z ν → SectionIntegral_d pairs w K H z γ X ν →
      Charge_d pairs w K₂ H₂ z τ → Marginal_d M δ τ ν →
      Charge_d pairs w D₂ V₂ z φ → SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ →
      PairedMasks_d pairs w D₂ V₂ z φ κ s Y T₀ x Y T₁ y) :
    NamedAgreement_d M I₂ J₂ C₂ u₂ h σ := by
  have st := stage
  have st' := stage₂
  obtain_dep ⟨ord,hb,top,reg,ba,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,ba₂,_,_,_,_,_,_,_,_,_,_,_,alg₂,_⟩ := st'
  obtain ⟨big,hi,roof⟩ := full_stage_order Z stage₂ pp
  obtain_dep ⟨a,na,ta,ca⟩ := actual_charge Z hw py stage table enum onto
  obtain_dep ⟨v,nv,pull,pass⟩ := named_restriction Z ord hb top ba₂.toBoolean_d alg.toBoolean_d
    cols.1.toBh_d na enum onto
  have cv := continuous_pull Z ba₂ ord alg na cols.1 ca pull
  obtain_dep ⟨u,nu,view,ct⟩ := continuous_section Z hw py stage₂ table₂ enum onto ord hb top nv cv
  obtain_dep ⟨U,tab,ds⟩ := state_digits Z ord hb top reg nu
  have truth := force_digits Z ord hb top enum onto tab ds nu
  have live := fun d (hd : M.mem d D₂) hz => joint_positive Z hw py enum onto stage part stage₂
    table table₂ cols na ta nv pass nu view hd hz
  apply comparison_agreement Z hw alg₂ ord enum onto pp big hi roof nt nt' tx ty sw reg hb top nu truth
    ct live sub closed gen full proj sec onpos mv
    (fun _ _ xy => ⟨fg.input_mem_of_pairMember xy,fg.output_mem_of_pairMember xy⟩)
  intro y x yx r hr
  obtain_dep ⟨γ,ν,τ,φ,ch,first,input,cost,margin,second,output,pays⟩ :=
    joint_probe Z hw enum onto stage stage₂ table table₂ cols na ta nv nu view pull truth hr
  exact ⟨φ,second,pays,balanced γ ν τ φ ch first input cost margin second output,
    data _ _ yx γ ν τ φ ch first input cost margin second output⟩

include hw py onto stage part stage₂ table table₂ cols sw balanced pp proj sec onpos nt mt fg
  sub closed gen full in
theoremₛ joint_comparison
    (data : ∀ T, PartRead Z w I₂ J₂ C₂ σ Y D₂ T → ∀ y x, ent y x h →
      ∀ γ ν τ φ, Charge_d pairs w K H z γ →
      Charge_d pairs w D V z ν → SectionIntegral_d pairs w K H z γ X ν →
      Charge_d pairs w K₂ H₂ z τ → Marginal_d M δ τ ν →
      Charge_d pairs w D₂ V₂ z φ → SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ →
      PairedMasks_d pairs w D₂ V₂ z φ κ s Y T x Y T y) :
    NamedAgreement_d M I₂ J₂ C₂ u₂ h σ := by
  have st := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain ⟨big,hi,roof⟩ := full_stage_order Z stage₂ pp
  obtain_dep ⟨T',read⟩ := part_digits Z alg pp big hi roof nt enum onto
  exact joint_comparison_of_reads Z hw py enum onto stage part stage₂ table table₂ cols sw balanced
    pp proj sec onpos nt fg sub closed gen full nt mt read read (data _ read)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
