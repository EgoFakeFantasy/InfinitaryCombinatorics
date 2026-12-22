import Formalizations.UniversalNull.AvailableSection
import Formalizations.UniversalNull.ForceSectionState

/-! Select one section-integral name before specifying the external marginal. Every integral of the given name then lifts, for all events of the full random stage. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate SectionIteration_d / sectionIteration_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
    (∀ σ, charge_sat_l(w,K,H,z,σ) →
      ∃ φ, charge_sat_l(w,D,V,z,φ) ∧ sectionIntegral_sat_l(w,K,H,z,σ,X,φ)) ∧
    ∀ I J i v, cond_order_sat_l(I,J,I) → i ∈ I → (∀ p ∈ I, entry_sat_l(p,i,J)) →
      namedCharge_sat_l(w,I,J,i,K,H,z,v) →
      ∃ u, namedCharge_sat_l(w,I,J,i,D,V,z,u) ∧ namedSection_sat_l(w,K,H,z,D,V,z,X,I,J,i,v,u) ∧
        ∀ N O a γ σ φ, regular_sat_l(I,J,N,O,a) → BooleanZF.cba_sat_l(N,O,a) →
          charge_sat_l(w,K,H,z,σ) → integratesTo_sat_l(w,I,J,i,N,O,a,K,H,z,γ,v,σ) →
          charge_sat_l(w,D,V,z,φ) → sectionIntegral_sat_l(w,K,H,z,σ,X,φ) →
          integratesTo_sat_l(w,I,J,i,N,O,a,D,V,z,γ,u,φ)⟫
end

include onto in
theoremₛ section_iteration : SectionIteration_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X hw py stage table
  refine ⟨fun _ cost => section_ground Z hw stage table enum onto cost,?_⟩
  intro I J i v ord hi top nv
  have ready := available_section Z hw py stage table enum onto ord hi
  obtain_dep ⟨u,nu,view⟩ := choose_section Z ord enum onto hi top nv ready
  refine ⟨u,nu,named_section Z ord enum onto hi top nv nu view,?_⟩
  intro N O a γ σ φ reg alg price int res sect
  apply section_tower Z hw alg ord reg enum onto hi top nv price nu view int res sect
  have real := actual_realizations Z stage table
  obtain_dep ⟨ob,_,_,base,ba,_⟩ := stage
  intro y hy n hn
  exact digit_cuts Z hw ba ⟨n,hn⟩ (separate_payoffs Z hy ob base enum onto real)

def sectionIteration : Sentence := ⟨sectionIteration_m,sectionIteration_m_freeClosed⟩

theoremₛ derives_sectionIteration : Derives ZFC sectionIteration := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sectionIteration_sat_l (ZFC.models_zf_l z) η).mpr (section_iteration z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
