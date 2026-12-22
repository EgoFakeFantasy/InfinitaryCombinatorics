import Formalizations.UniversalNull.ForwardSlotLift

/-! Choose both projection sections before any rate or test. A single lifted average works for every old clopen slot. -/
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
open Prefix Compression Support

section
variable (Z' : M.Models ZF)
local_alias "Ω₀" => kpair_interpretation_l M (And.left Z') (KP.exists_pair (ZF.modelsKP Z'))
set_predicate SharedForwardTruth_d / sharedForwardTruth_m () bound in M using Ω₀,Z',Z'.1 :=
  ⟪∀ w P N O I₀ J₀ z g₀ Λ Θ, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cellBasis_sat_l(w,P,N,O,I₀,J₀,z,g₀,Λ,Θ) →
    ∃ m, (∀ x y, entry_sat_l(x,y,m) ↔ x ∈ P ∧ Formula.satisfies_extensionalEq_iff_eq(y,x)) ∧
      realizesChange_sat_l(w,P,P,m) ∧
    ∀ Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Z₀,L₀,a₀,B,R,b,K,H,D,V,I,J,C,Φ,Ψ,F,δ',j',h₀,X) →
    ∀ Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Y,L,o,B₀,R₀,b₀,K₀,H₀,D₀,V₀,B₃,R₃,b₃,Φ₀,Ψ₀,F₀,δ₀,j₀,h₁,X₁) →
    ∀ K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,D₀,V₀,z,B₃,R₃,b₃,K₃,H₃,D₃,V₃,I₃,J₃,C₃,Φ₃,Ψ₃,F₃,δ₁,j₃,h₃,X₃) →
    ∀ Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄, randomLayer_sat_l(w,P,N,I₀,J₀,Λ,z,Z₄,L₄,o₄,B₄,R₄,b₄,K₄,H₄,D₄,V₄,I₄,J₄,C₄,Φ₄,Ψ₄,F₄,δ₄,j₄,h₄,X₄) →
    ∀ ρ h p q i₀ i₁, inputSwap_sat_l(D₀,V₀,z,Φ₀,Ψ₀,D₃,V₃,Φ₃,Ψ₃,j₃,ρ,h) →
      projectSection_sat_l(B₃,R₃,B₄,R₄,p,i₀) → projectSection_sat_l(B,R,B₄,R₄,q,i₁) →
    ∃ l₀ p' L₃ l₁ q' l₁',
      inputPath_sat_l(D₄,V₄,z,Φ₄,Ψ₄,D₃,V₃,z,Φ₃,Ψ₃,i₀,l₀) ∧
      inputPath_sat_l(D₄,V₄,z,Φ₄,Ψ₄,D,V,z,Φ,Ψ,i₁,l₁) ∧
      projectSection_sat_l(I₃,J₃,I₄,J₄,p',L₃) ∧ projectSection_sat_l(I,J,I₄,J₄,q',l₁') ∧
      (∀ x y, entry_sat_l(x,y,L₃) ↔ x ∈ I₄ ∧ ∃ v, entry_sat_l(x,v,l₀) ∧ entry_sat_l(v,y,h)) ∧
      (∀ x y, entry_sat_l(x,y,l₁') ↔ x ∈ I₄ ∧ entry_sat_l(x,y,l₁)) ∧
      ∀ r₀ χ σ u v, inputChange_sat_l(P,D₀,V₀,z,Φ₀,Ψ₀,m,r₀,χ) →
        sampledLift_sat_l(w,P,N,I₀,J₀,z,g₀,Λ,Θ,B,R,b,K,H,X,C,I,J,D,V,F,h₀,Y,L,o,K₀,H₀,D₀,V₀,δ₀,j₀,h₁,X₁,χ,σ,u) →
        forwardAverage_sat_l(w,B,R,b,Y,L,o,K₀,H₀,z,D₀,V₀,z,δ₀,X₁,σ,v) →
        ∃ u₃, forwardAverage_sat_l(w,I,J,C,D₀,V₀,z,K₃,H₃,z,D₃,V₃,z,δ₁,X₃,u,u₃) ∧
          ∀ T a a', entry_sat_l(T,a,Ψ₀) → entry_sat_l(T,a',Ψ₃) →
            cellTruth_sat_l(B,R,b,D₀,V₀,v,a,i₀,i₁) → cellTruth_sat_l(I,J,C,D₃,V₃,u₃,a',L₃,l₁')⟫
end

include onto in
theoremₛ shared_forward_truth : SharedForwardTruth_d zf := by
  intro w P N O I₀ J₀ z g₀ Λ Θ hw py basis
  obtain_dep ⟨m,id,chart⟩ := identity_change Z hw py enum onto
  refine ⟨m,id,chart,?_⟩
  intro Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X lo
    Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁ lower
    K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃ upper
    Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄ root ρ h p q i₀ i₁ ey left right
  obtain_dep ⟨l₀,p₀,l₀',path₀,one,on₀,_⟩ := lift_layer_path Z hw py enum onto upper root left
  obtain_dep ⟨l₁,q',l₁',path₁,two,on₁,_⟩ := lift_layer_path Z hw py enum onto lo root right
  obtain_dep ⟨s,t,sw,read⟩ := input_swap_section Z upper ey
  obtain_dep ⟨p',L₃,proj,_,comp⟩ := join_sections Z sw.1 sw.2 one.1 one.2
  have flip i y (iy : ent i y L₃) : ∃ x, ent i x l₀' ∧ ent x y h := by
    obtain_dep ⟨x,ix,xy⟩ := (comp _ _).mp iy
    exact ⟨x,ix,((read _ _).mp xy).2⟩
  refine ⟨l₀,p',L₃,l₁,q',l₁',path₀,path₁,proj,two,?_,on₁,?_⟩
  · intro i y
    constructor
    · intro iy
      obtain_dep ⟨x,ix,xy⟩ := flip _ _ iy
      obtain ⟨hi,first⟩ := (on₀ _ _).mp ix
      exact ⟨hi,x,first,xy⟩
    rintro ⟨hi,x,ix,xy⟩
    have ix' := (on₀ _ _).mpr ⟨hi,ix⟩
    exact (comp _ _).mpr ⟨x,ix',(read _ _).mpr ⟨one.2.1.output_mem_of_pairMember ix',xy⟩⟩
  intro r₀ χ σ u v act first avg
  have stage := lo
  obtain_dep ⟨_,_,pt,_,_,_,_,_,_,_,_,_,st,_⟩ := stage
  obtain ⟨od,hc,top⟩ := full_stage_order Z st pt.1
  obtain_dep ⟨u₃,topAvg⟩ := layer_average Z hw py enum onto upper od hc top (sampled_charge Z hw py enum onto first)
  exact ⟨u₃,topAvg,fun _ _ _ => forward_slot_lift Z hw py enum onto basis lo lower upper chart first act ey
    avg topAvg root id left right path₀ path₁ on₀ on₁ (fun _ _ xy => two.2.1.output_mem_of_pairMember xy) flip⟩

def sharedForwardTruth : Sentence := ⟨sharedForwardTruth_m,sharedForwardTruth_m_freeClosed⟩

theoremₛ derives_sharedForwardTruth : Derives ZFC sharedForwardTruth := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sharedForwardTruth_sat_l (ZFC.models_zf_l z) η).mpr (shared_forward_truth z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
