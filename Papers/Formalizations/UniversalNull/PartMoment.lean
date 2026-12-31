import Formalizations.UniversalNull.PositiveCarrier
import Formalizations.UniversalNull.RatedInput
import Formalizations.UniversalNull.PartAverage
import Formalizations.UniversalNull.NameMoment
import Formalizations.UniversalNull.PairedMasks

/-! The positive order and its regular-open completion give the same masked mean in both presentations. -/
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
    (read : PartRead Z w I J C σ Y D U)
    (pr : Charge_d pairs w K₂ H₂ z τ) (cost : Charge_d pairs w D V z ν)
    (margin : Marginal_d M δ τ ν)

include stage part onto nt in
theoremₛ diagonal_agreement (id : ∀ x y, ent x y h ↔ M.mem x Y ∧ y = x) :
    NamedAgreement_d M I J C σ h σ := by
  obtain ⟨ord,hc,top⟩ := full_stage_order Z stage part
  apply force_agreement Z ord hc top enum onto nt.1 nt.1
  intro Γ gs e chk inj full a d va vd x y r xy xr
  obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp (preserves_zfc_l ord Z gs).1 e inj full xy
  obtain rfl := ((id _ _).mp pq).2
  obtain rfl := qval_unique_l va vd
  exact ⟨_,xr,same_digit_value (preserves_zfc_l ord Z gs)
    ((read_charge Z ord gs hc top e chk nt va).2.1 _ _ xr).1⟩

include hw onto stage part stage₂ cols nt read pr cost margin in
theoremₛ part_moment (alg : Cba_d pairs Y L o) (hx : M.mem x Y) (wa : ent W₁ d δ)
    (est : MaskMean_d pairs w Y D V z ν U x d r) :
    NameMoment_d pairs w I J C K₂ H₂ z τ W₁ σ Y x r := by
  obtain ⟨oi,hc,hi⟩ := full_stage_order Z stage part
  obtain_dep ⟨h,_,id⟩ := complete_identity Z alg
  have ag := diagonal_agreement Z enum onto stage part nt id
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := st
  obtain_dep ⟨_,_,_,reg,ba,_⟩ := stage₂
  obtain_dep ⟨s,T,Q,truth,sw,ms⟩ := name_moment Z hw ba hx oi reg enum onto hc hi nt pr
    (cols.1.function.input_mem_of_pairMember wa)
  obtain_dep ⟨R',sq,mr⟩ := est
  have value := part_average Z hw big part reg cols ba oi hc hi enum onto nt nt ag truth read
    hx hx ((id _ _).mpr ⟨hx,rfl⟩) sw wa sq pr cost margin ms
  have sep := switched_separate Z hw big read.1 hx sq (part_separate Z big part oi hc hi nt enum onto read hx)
  have rs := expected_unique Z hw cost (fun n hn => digit_cuts Z hw big ⟨n,hn⟩ sep) mr value
  obtain_dep ⟨hs,J',I',H',F',f,t,pan,tr,ultra,lim,col,mean,st⟩ := ms
  exact ⟨T,Q,truth,sw,mr.1,J',I',H',F',f,t,pan,tr,ultra,lim,col,mean,
    value_agreement Z mr.1 hs (mean_real Z hw tr col.1 mean) rs st hw⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
