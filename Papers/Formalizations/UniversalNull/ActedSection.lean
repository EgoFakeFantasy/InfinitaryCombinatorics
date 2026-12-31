import Formalizations.UniversalNull.ReopenedMask
import Formalizations.UniversalNull.SectionView
import Formalizations.UniversalNull.KernelMarks

/-! For an arbitrary forcing base, section averaging after a change and a mask can be read using the original thresholds. -/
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
open Prefix
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
    (cols : PriceColumns_d pairs Y L o B R K H z D V F Φ δ j)

    {χ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (map : Cbh_d pairs Y L o Y L o χ) (hom : Cbh_d pairs D V z D V z h)
    (comm : ∀ p q a d, ent p q χ → ent p a j → ent q d j → ent a d h)
    (idle : ∀ U a, ent U a Ψ → ent a a h)

variable (action : Cbh_d pairs K H z K H z G)
    (square : ∀ I J, ent I J G → ∃ p q, ent I p δ ∧ ent J q δ ∧ ent p q χ)
    (wb : M.mem W₁ K)
    (xy : ent x y h) (wd : ent W₁ d₀ F)
    (mt : Meet_d pairs D V y d₀ d₁)
    (ord : Cond_order_d M N O N)
    (hp : M.mem p N) (top : ∀ a, M.mem a N → ent a p O)
    (nt : NamedCharge_d M w N O p K H z s)
    (nu : NamedCharge_d M w N O p D V z u)
    (tu : TruthDigits_d M w N O p u D Y₀ T₁)
    (view : SectionView Z ord w p K H z X s u)

include hw py src pos cols onto stage table map hom comm idle action square wb xy wd mt hp top nt nu tu view in
theoremₛ acted_section :
    ∃ U, ConditionalValue Z ord p s w K H z U x T₁ d₁ ∧
      ∀ n, M.mem n w → ∀ I, DigitCuts_d pairs w K H z X x n I →
      ∃ J, DigitCuts_d pairs w K H z U x n J ∧ ∀ i d, ent i d J ↔
        ∃ a b, ent i a I ∧ ent a b G ∧ Meet_d pairs K H b W₁ d := by
  have act := table
  obtain_dep ⟨_,_,_,_,_,_,_,tab⟩ := act
  have st := stage
  obtain_dep ⟨_,_,_,_,ba,_⟩ := st
  have hx := hom.function.input_mem_of_pairMember xy
  obtain_dep ⟨M₀,tm,marks⟩ := mapped_marks Z tab action.function
  obtain_dep ⟨U,sw⟩ := switched_marks Z hw ba tm wb
  refine ⟨U,?_,fun _ hn _ cut => acted_cuts Z hw tab hx ba action.toBh_d tm marks wb sw hn cut⟩
  have raw := section_conditional Z hw ord hp top nt nu tu mt.1 view
  have ag := kernel_marks Z hw py src pos cols enum onto stage table map hom comm idle action square
    tm marks sw xy wb wd mt
  intro Γ gs
  obtain_dep ⟨ι,a,r,chk,inj,full,va,est,read⟩ := raw Γ gs
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := N) (R := O) (z := N) (G := Γ) enum onto
  exact ⟨ι,a,r,chk,inj,full,va,reopened_mask Z hw py (preserves_zfc_l ord Z gs) ι inj full stage
    table action.toBh_d tm marks wb sw hx ag seq surj est,read⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
