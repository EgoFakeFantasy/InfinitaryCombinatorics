import Formalizations.UniversalNull.LayerMoment
import Formalizations.UniversalNull.StateLift
import Formalizations.UniversalNull.ConditionalEstimate

/-! The tower hypothesis for a changed Radon–Nikodym lift, verified at every generic of the base. -/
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
    (partRead : PartRead Z w I J C u D₀ D U)
    (hx : M.mem x D₀)
    (sw : SwitchedTable_d pairs w D₀ D V z d U X₀)
variable {Q₀ Q₂ : M.Domain}
    (alg : Cba_d pairs D₀ V₀ z₀) (zx : ent z₀ z h₀) (zy : ent z₀ z₀ h₁)
    (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁) (xv : ent x x₁ χ) (x₁d : M.mem x₁ D₀)
    (mt : Meet_d pairs D₀ V₀ x₁ Y₂ d₁)
    (xx : M.mem X₂ D) (yb : M.mem Y₁ K) (yy : ent Y₁ y F) (md : Meet_d pairs D V X₂ y d)
    (tv : TruthDigits_d M w B R b v D₀ K Q₀)
    (sq : SwitchedTable_d pairs w D₀ K H z Y₁ Q₀ Q₂)

include hw py stage table na ta basis cols ns avg cuts onto part lift nu
    partRead hx sw alg zx zy ix iy xv x₁d mt xx yb yy md tv sq in
theoremₛ rate_condition :
    ConditionalValue Z stage.1 b a w D V z X₀ x Q₂ d₁ := by
  intro Ω gen
  have st := stage
  obtain_dep ⟨od,hb,top,_,_,names,_⟩ := st
  obtain_dep ⟨_,s,rule,flat⟩ := lift
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨ι,chk,full,inj⟩ := check_map_l od zf gen gb
  obtain_dep ⟨A',va⟩ := name_value_l (R := R) (z := B) (U := Ω) names.1
  obtain_dep ⟨T',vt⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.1
  obtain_dep ⟨P',vp⟩ := name_value_l (R := R) (z := B) (U := Ω) names.2.2.1
  have vals : FactorValue Z B R b A T t Ω ι A' T' P' := ⟨chk,inj,full,va,vt,vp⟩
  obtain_dep ⟨a',av⟩ := name_value_l (R := R) (z := B) (U := Ω) na.1
  obtain_dep ⟨σ',vσ⟩ := name_value_l (R := R) (z := B) (U := Ω) ns.1
  obtain_dep ⟨v₀',vv⟩ := name_value_l (R := R) (z := B) (U := Ω) avg.1.1
  obtain_dep ⟨v',sv⟩ := name_value_l (R := R) (z := B) (U := Ω) rule.1
  have rates := read_rated Z od rule gen gb ι vals vσ sv
  have pv := read_charge Z od gen hb top ι chk avg.1 vv
  obtain_dep ⟨r,est,correct⟩ := layer_moment Z hw py gen gb stage table na ta ι vals basis cols ns avg cuts
    av pv vσ vv sv rates enum onto part flat nu partRead hx sw alg zx zy ix iy xv x₁d mt xx yb yy md tv sq
  exact ⟨ι,a',r,chk,inj,full,av,est,correct⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
