import Formalizations.UniversalNull.AverageRate
import Formalizations.UniversalNull.RatedInput
import Formalizations.UniversalNull.SwitchGeneric
import Formalizations.UniversalNull.CommonMasks

/-! Forcing a ground mask and taking the corresponding core image in the base extension give precisely the same section. -/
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
    {ρ' y' : (Ext).Domain}
    (read : InterpretsMasks_d tar (ι w) P' A' (ι I₀) (ι Λ) (ι Δ) ρ')
    (ay : Entry_d Ext (ι i) y' ρ')

include hw py gen gb stage vals basis cols read ay in
theoremₛ known_mask (ix : ent i x h₀) :
    ∀ j, (Ext).mem j y' ↔ hit x j := by
  obtain_dep ⟨_,nat,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  obtain_dep ⟨rand,orig,_,_,book,code⟩ := basis
  have st := stage
  obtain_dep ⟨od,_,_,_,_,_,_,step,big,_,_,_,_,_,_,reg,_⟩ := st
  obtain_dep ⟨chk,inj,full,va,vt,vp⟩ := vals
  obtain_dep ⟨u,v,G,ck,cl,tab,ff,map⟩ := cols
  have eq := Z.1.eq_of_same_members z₀ z (fun i => iff_of_false (orig.2.1 i) (reg.2.1 i))
  subst z₀
  obtain_dep ⟨X,first,mem⟩ := image_section Z od step big reg gen va vt gb ι inj full chk hw py book vp
    rand orig ck cl tab ff map rnd nat ix
  have second := mask_image Z code ez ι inj full read (ff.input_mem_of_pairMember ix) ay
  have same := core_image_unique Z hw py book rand ez ι inj full nat rnd first second
  exact same ▸ mem

include stage gen gb vals in
theoremₛ mask_with_base (hx : M.mem x D) (yy : ent Y y F) (m : Meet_d pairs D V x y d) (q : (Ext).Domain) :
    hit d q ↔ hit x q ∧ ∃ p, Ω p ∧ M.mem p Y := by
  have st := stage
  obtain_dep ⟨od,_,_,base,_,_,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := st
  exact section_mask Z od step big reg alg pr coord base emb gen vals.2.2.2.1 vals.2.2.2.2.1 gb hx yy m q

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
