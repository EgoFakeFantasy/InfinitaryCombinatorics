import Formalizations.UniversalNull.NaturalLift
import Formalizations.UniversalNull.PartAdjunction

/-! Transport a lifted probability along a complete embedding of its naming forcing and a compatible square of the measured algebras. -/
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
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth RandomInput

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate LiftComparison_d / liftComparison_m () bound in M using L₀ :=
  ⟪∀ w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ I₀ J₀ B R b K H z A T t W C S c f D V F E k Ψ Φ I₁ J₁ p Δ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,o,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁) →
    positivePart_sat_l(K₀,E₀,o,I₀,J₀) →
    randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I₁,J₁) → projectSection_sat_l(B,R,B₀,R₀,p,Δ) →
    (∃ h q l, inputPath_sat_l(K₀,E₀,o,Φ₁,Ψ₁,D,V,z,Φ,Ψ,Δ,h) ∧ projectSection_sat_l(I₁,J₁,I₀,J₀,q,l) ∧
      ∀ X Y, entry_sat_l(X,Y,l) ↔ X ∈ I₀ ∧ entry_sat_l(X,Y,h)) ∧
    ∀ h q l, inputPath_sat_l(K₀,E₀,o,Φ₁,Ψ₁,D,V,z,Φ,Ψ,Δ,h) → projectSection_sat_l(I₁,J₁,I₀,J₀,q,l) →
      (∀ X Y, entry_sat_l(X,Y,l) ↔ X ∈ I₀ ∧ entry_sat_l(X,Y,h)) →
      ∀ N₄ O₄ I₄ J₄ z₅ Λ₄ Δ₄ K₄ H₄ z₄ D₄ V₄ X₄ h₄ χ₄ δ₄ Y₄ K₅ H₅ D₅ V₅ X₅ h₅ χ₅ δ₅ Y₅ m₄ n₄ hᵣ σ₄ u₄ F₄ g₄ L₄ o₄ j₄ σ₅ u₅ F₅ L₅ o₅ j₅ v₀ v₁,
        ratedSquare_sat_l(w,P,N₄,O₄,I₄,J₄,z₅,Λ₄,Δ₄,K₄,H₄,z₄,D₄,V₄,X₄,h₄,χ₄,δ₄,Y₄,K₅,H₅,D₅,V₅,X₅,h₅,χ₅,δ₅,Y₅,m₄,n₄,hᵣ) →
        namedCharge_sat_l(w,B₀,R₀,b₀,Y₄,L₄,o₄,σ₄) → namedCharge_sat_l(w,B,R,b,Y₅,L₅,o₅,σ₅) →
        stateLift_sat_l(B₀,R₀,b₀,A₀,T₀,t₀,C₀,S₀,K₀,E₀,o,I₀,J₀,σ₄,u₄,w,K₄,H₄,z₄,D₄,V₄,F₄,I₄,J₄,h₄,g₄,Λ₄,Δ₄,X₄,χ₄,Y₄,L₄,o₄,δ₄,j₄) →
        stateLift_sat_l(B,R,b,A,T,t,C,S,D,V,z,I₁,J₁,σ₅,u₅,w,K₅,H₅,z₅,D₅,V₅,F₅,I₄,J₄,h₅,g₄,Λ₄,Δ₄,X₅,χ₅,Y₅,L₅,o₅,δ₅,j₅) →
        nmap_sat_l(Δ,σ₄,v₀) → namedAgreement_sat_l(B,R,b,v₀,m₄,σ₅) → nmap_sat_l(l,u₄,v₁) →
        namedAgreement_sat_l(I₁,J₁,C,v₁,hᵣ,u₅)⟫

theoremₛ lift_comparison (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LiftComparison_d pairs := by
  intro w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ I₀ J₀ B R b K H z A T t W C S c f D V F E k Ψ Φ I₁ J₁ p Δ hw py old lo stage hi baseLeg
  constructor
  · have one := old
    have two := stage
    obtain_dep ⟨_,_,_,ro,_⟩ := one
    obtain_dep ⟨_,_,_,ro',_⟩ := two
    obtain rfl := Z.1.eq_of_same_members o z (fun a => iff_of_false (ro.2.1 a) (ro'.2.1 a))
    obtain_dep ⟨h,q,l,sq⟩ := stable_random Z hw py enum onto baseLeg.1 old stage lo.1 hi.1
    have path := input_path_of_square Z old stage baseLeg.2 sq
    obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,raw,_⟩ := sq
    exact ⟨h,q,l,path,⟨part_projection Z lo hi pr,part_section Z lo hi pr sec⟩,raw⟩
  intro h q l path topLeg raw N₄ O₄ I₄ J₄ z₅ Λ₄ Δ₄ K₄ H₄ z₄ D₄ V₄ X₄ h₄ χ₄ δ₄ Y₄ K₅ H₅ D₅ V₅ X₅ h₅ χ₅ δ₅ Y₅ m₄ n₄ hᵣ σ₄ u₄ F₄ g₄ L₄ o₄ j₄ σ₅ u₅ F₅ L₅ o₅ j₅ v₀ v₁
    data ns nt lift₀ lift₁ sm ag lm
  exact natural_lift Z hw py stage enum onto old path lo hi raw data ns nt lift₀ lift₁ baseLeg topLeg sm ag lm

def liftComparison : Sentence := ⟨liftComparison_m,liftComparison_m_freeClosed⟩

theoremₛ derives_liftComparison : Derives ZFC liftComparison := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (liftComparison_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (lift_comparison z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
