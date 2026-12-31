import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.ActualCharge
import Formalizations.UniversalNull.ComparisonAgreement
import Formalizations.UniversalNull.JointProbes
import Formalizations.UniversalNull.MaskClopens
import Formalizations.UniversalNull.MaskProduct

/-! Testing all ground prices on one generating family suffices for equality over a full random input. -/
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
variable (nt : NamedCharge_d M w I J C Y L o σ)
    (nu : NamedCharge_d M w I J C Y₁ L₁ a₁ u)
    (fg : fn h Y₁ Y)

include hw py onto bs stage part table basis mask nt nu fg in
theoremₛ single_comparison
    (data : ∀ T U, PartRead Z w I J C σ Y D T → PartRead Z w I J C u Y₁ D U →
      ∀ y x, ent y x h → ∀ γ ν, Charge_d pairs w K H z γ → Charge_d pairs w D V z ν →
        SectionIntegral_d pairs w K H z γ X ν →
        ∀ i W a t d, ent i a h₀ → ent W t F → Meet_d pairs D V a t d →
        ∀ r s, MaskMean_d pairs w Y D V z ν T x d r → MaskMean_d pairs w Y₁ D V z ν U y d s →
          ValueEq_d M r s) :
    NamedAgreement_d M I J C u h σ := by
  obtain_dep ⟨_,_,_,src,pos⟩ := bs
  have left := stage_generated Z hw py src pos stage enum onto
  have f₀ := complete_mask Z hw py enum onto stage basis mask
  have st := stage
  obtain_dep ⟨ord,hb,high,reg,ba,_,_,_,_,_,_,_,_,_,_,_,alg,emb,_,_,_,_,read⟩ := st
  obtain_dep ⟨G,sub,stable,rect,l,r,top⟩ := mask_product Z ba basis.2.2.1 alg f₀ emb.1
    (Q := K) (fun _ h => h) (fun _ _ _ _ _ m => m.1) (fun _ h => h.1)
  have gen A (old : Old_d pairs D V z A) (incl : M.MemberSubset G A) : M.MemberSubset D A := by
    apply left.2.2.2 A old
    · intro p x _ _ px
      obtain_dep ⟨_,W,_,wx⟩ := (read _ _).mp px
      exact incl _ (r _ _ (emb.1.function.input_mem_of_pairMember wx) wx)
    intro W x wx
    obtain_dep ⟨i,ix⟩ := mask_clopen Z hw py enum onto stage basis mask wx
    exact incl _ (l _ _ ix)
  obtain ⟨big,hc,roof⟩ := full_stage_order Z stage part
  obtain_dep ⟨T',tx⟩ := part_digits Z alg part big hc roof nt enum onto
  obtain_dep ⟨U',ty⟩ := part_digits Z alg part big hc roof nu enum onto
  obtain_dep ⟨a,na,ta,ca⟩ := actual_charge Z hw py stage table enum onto
  have live := fun d (hd : M.mem d D) nz => mark_payment Z ord reg enum onto hb high na ta
    (actual_live Z enum onto stage table) hd nz
  obtain_dep ⟨ι,sw,id⟩ := complete_identity Z alg
  obtain_dep ⟨p,pr,sec,rule⟩ := identity_section Z I J
  apply comparison_agreement Z hw alg ord enum onto part big hc roof nt nu tx ty sw reg hb high na ta
    ca live sub stable gen top pr sec (fun _ _ hx xy => (rule _ _).mpr ⟨hx,((id _ _).mp xy).2⟩)
    (nmap_identity_l zf rule nu.1) (fun _ _ xy => ⟨fg.input_mem_of_pairMember xy,fg.output_mem_of_pairMember xy⟩)
  intro y x yx q hq
  obtain_dep ⟨γ,ν,pr',ch,base,pays⟩ := single_probe Z hw enum onto stage table na ta hq
  refine ⟨ν,ch,pays,?_,?_⟩
  · intro x y a b xy xa yb
    obtain rfl := ((id _ _).mp xy).2
    obtain rfl := ch.1.choose_spec.2.1.2 _ _ _ xa yb
    exact same_digit_value Z (ch.2.1 _ _ xa).1
  intro d hd
  obtain_dep ⟨i,W,a,b,_,ia,wb,m⟩ := rect _ hd
  exact ⟨d,(id _ _).mpr ⟨sub _ hd,rfl⟩,data _ _ tx ty _ _ yx γ ν pr' ch base i W a b d ia wb m⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
