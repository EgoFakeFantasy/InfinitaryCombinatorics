import Formalizations.UniversalNull.NameMoment
import Formalizations.UniversalNull.ActualCharge
import Formalizations.UniversalNull.RateIdentity

/-! The data needed at a single sampling step. The lift is an actual flattened name with a rate in every extension. All test moments are derived below. -/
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
open Prefix Support
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
variable {I₀ J₀ h₀ D₀ H₀ δ₀ F₀ h₁ χ j₀ x₁ : M.Domain}

section
variable (Z₀ : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z₀) (KP.exists_pair (ZF.modelsKP Z₀))
set_predicate SampledLift_d / sampledLift_m (w P N I₀ J₀ z g Λ Δ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
    in M using Ω₀,Z₀,Z₀.1 :=
  ⟪namedCharge_sat_l(w,B,R,b,Y,L,o,σ) ∧ BooleanZF.cba_sat_l(D₀,V₀,z) ∧
    BooleanZF.cbh_sat_l(D₀,V₀,z,D₀,V₀,z,χ) ∧ inclusion_sat_l(I₀,J₀,z,D₀,V₀,z,h₁) ∧
    (∀ x ∈ D₀, ∀ n ∈ w, ∃ U, digitCuts_sat_l(w,K₀,H₀,z,X₁,x,n,U)) ∧
    ∃ A T t W S c f E k Ψ Φ Q F₀,
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) ∧
      actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) ∧ positivePart_sat_l(D,V,z,I,J) ∧
      maskColumn_sat_l(w,P,N,I₀,Λ,B,R,b,t,C,S,D,h₀) ∧ inclusion_sat_l(I₀,J₀,z,D,V,z,h₀) ∧
      stateLift_sat_l(B,R,b,A,T,t,C,S,D,V,z,I,J,σ,u,w,K₀,H₀,z,D₀,V₀,F₀,I₀,J₀,h₁,g,Λ,Δ,X₁,χ,Y,L,o,δ₀,j₀)⟫
end

variable (basis : CellBasis_d pairs w P N O I₀ J₀ z g Λ Δ)
    (layer : SampledLift_d zf w P N I₀ J₀ z g Λ Δ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z D₀ V₀ z δ₀ X₁ σ v)
    (price : Charge_d pairs w D V z ν) (base : Charge_d pairs w K H z μ)
    (input : SectionIntegral_d pairs w K H z μ X ν)
    (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁) (yb : M.mem Y₁ K)
    (yy : ent Y₁ y F) (md : Meet_d pairs D V X₂ y d)

include hw py onto basis layer avg price input ix iy yb yy md in
theoremₛ lift_moment (partRead : PartRead Z w I J C u D₀ D U)
    (sw : SwitchedTable_d pairs w D₀ D V z d U X₀)
    (xv : ent x x₁ χ) (mt : Meet_d pairs D₀ V₀ x₁ Y₂ d₁)
    (est : Expected_d pairs w D V z ν X₀ x r) : NameMoment_d pairs w B R b K H z μ Y₁ v D₀ d₁ r := by
  obtain_dep ⟨ns,alg,first,inc,cuts,A,T,t,W,S,c,f,E,k,Ψ,Φ,Q,F₀,stage,table,part,cols,ii,lift⟩ := layer
  obtain_dep ⟨a,na,ta,_⟩ := actual_charge Z hw py stage table enum onto
  have nu := lift_charge Z hw py enum onto stage ns part lift
  have st := stage
  obtain_dep ⟨ord,hb,top,reg,ba,_⟩ := st
  obtain_dep ⟨T₀,tq,ds⟩ := state_digits Z ord hb top reg avg.1
  have tv := force_digits Z ord hb top enum onto tq ds avg.1
  obtain_dep ⟨T₁,sq⟩ := switched_marks Z hw ba tq yb
  exact ⟨T₀,T₁,tv,sq,rate_identity Z hw py stage table na ta basis cols ns avg cuts enum onto part lift nu
    partRead (first.function.input_mem_of_pairMember xv) sw alg ii.2.1 inc.2.1 ix iy xv
    (first.function.output_mem_of_pairMember xv) mt (ii.1.1.output_mem_of_pairMember ix) yb yy md tv sq
    price input est⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
