import Formalizations.UniversalNull.KnownMask
import Formalizations.UniversalNull.FlatMoment
import Formalizations.UniversalNull.ChangeMoments
import Formalizations.UniversalNull.ChooseRate

/-! A section of the flattened name has the same masked moment as the changed input, at each base generic. -/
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

    {I₀ J₀ h₀ z₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z₀ g Λ Δ)
    (cols : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)

    {D₀ H₀ δ₀ F₀ h₁ χ j₀ x₁ : M.Domain}
    (ns : NamedCharge_d M w B R b Y L o σ)
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z₀ D₀ V₀ z₀ δ₀ X₁ σ v)
    (cuts : ∀ x, M.mem x D₀ → ∀ n, M.mem n w → ∃ J, DigitCuts_d pairs w K₀ H₀ z₀ X₁ x n J)
    {σ' v₀' s' v' : (Ext).Domain}
    (av : Qval_d M B R B Ω a a')
    (pv : Charge_d tar (ι w) (ι D₀) (ι V₀) (ι z₀) v₀')
    (vσ : Qval_d M B R B Ω σ σ') (vv : Qval_d M B R B Ω v v₀')
    (sv : Qval_d M B R B Ω s v')
    (rates : FactorRate_d tar v' σ' A' T' P' (ι w) (ι K₀) (ι H₀) (ι z₀) (ι D₀) (ι V₀)
      (ι F₀) (ι I₀) (ι J₀) (ι h₁) (ι g) (ι Λ) (ι Δ) (ι X₁) (ι χ) (ι Y) (ι L) (ι o) (ι δ₀) (ι j₀))
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M D V z I J)
    (flat : FlatStage_d pairs B R C S D V z I J s u)
    (nu : NamedCharge_d M w I J C D₀ V₀ z₀ u)
    (partRead : PartRead Z w I J C u D₀ D U)
    (hx : M.mem x D₀) (wh : M.mem d D)
    (sw : SwitchedTable_d pairs w D₀ D V z d U X₀)

set_option maxHeartbeats 680000 in
include hw py gen gb stage table na ta vals basis cols ns avg cuts av pv vσ vv sv rates onto part flat nu
    partRead hx wh sw in
theoremₛ positive_moment (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁) (xv : ent x x₁ χ)
    (m : Meet_d pairs D₀ V₀ x₁ Y₂ d₁) (image : ∀ q, hit d q ↔ hit X₂ q)
    (ds : Entry_d Ext (ι d₁) s' v₀') :
    Expected_d tar (ι w) (ι D) (ι V) (ι z) a' (ι X₀) (ι x) s' := by
  obtain_dep ⟨_,nt,_,_,K',H',g',ρ',τ',f',u',ro,ba,data,ri,read,_,price,comp,input⟩ := rates
  have inj := vals.2.1
  have full := vals.2.2.1
  have ed := image_entry_iff_l ι inj full (KP.exists_pair kp) (ez).1
  have fs := cols
  obtain_dep ⟨_,_,_,_,_,_,ff,_⟩ := fs
  obtain_dep ⟨W',_,aw⟩ := ri.1.1.2.2 _ ((image_member_l ι inj full).mpr (ff.input_mem_of_pairMember ix))
  have test := known_mask Z hw py gen gb stage ι vals basis cols read aw ix
  obtain_dep ⟨r,_,dr⟩ := input.1.1.1.choose_spec.2.2.2 _ ((image_member_l ι inj full).mpr m.1)
  have mom := changed_moment ez input aw (x := ι x)
    ⟨ι x₁,ι Y₂,ι d₁,(ed _ _ _).mp xv,(ed _ _ _).mp iy,checked_meet Z ez ι inj full m,dr⟩
  have est := flat_moment Z hw py gen gb stage table na ta ι vals av ro ba data enum onto part flat sv nt nu
    partRead hx wh sw (fun q => (test q).trans (image q).symm) mom
  obtain_dep ⟨_,nat,_⟩ := factor_random Z hw py gen gb stage ι vals
  have err := average_rate Z hw py gen gb stage ι vals ns avg cuts vσ vv price comp input.1.1 input.1.2.1 m.1 dr ds
  exact expected_eq ez nat est (pv.2.1 _ _ ds).1 err

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
