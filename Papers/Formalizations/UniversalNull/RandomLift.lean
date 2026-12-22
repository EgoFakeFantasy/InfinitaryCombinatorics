import Formalizations.UniversalNull.LiftFloor

/-! One-dimensional lifting for every full random stage and every named charge, with old-column agreement and lower support. -/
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
open Forest Insertion BooleanZF Samples Samples.Pricing Samples.Average Samples.Disintegration Birth RandomInput
variable {Φ Ψ χ Δ Λ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)

variable (L₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomLift_d / randomLift_m () bound in M using L₀ :=
  ⟪∀ w P B R b K₀ H₀ z₀ A T t W C S c f D₀ V₀ F₀ E k Ψ Φ I₀ J₀,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) → booleanStage_sat_l(B,R) →
    randomStage_sat_l(w,P,B,R,b,K₀,H₀,z₀,A,T,t,W,C,S,c,f,D₀,V₀,F₀,E,k,Ψ,Φ) →
    positivePart_sat_l(D₀,V₀,z₀,I₀,J₀) →
    ∃ l, projectSection_sat_l(I₀,J₀,B,R,l,Φ) ∧
    ∀ K H z D V F I J h g Λ Δ X χ Y L o δ j σ,
      pricePersists_sat_l(w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j,B,R,b) →
      inclusion_sat_l(Y,L,o,D,V,z,j) → namedCharge_sat_l(w,B,R,b,Y,L,o,σ) →
      (∃ u, stateLift_sat_l(B,R,b,A,T,t,C,S,D₀,V₀,z₀,I₀,J₀,σ,u,w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j)) ∧
      ∀ u, stateLift_sat_l(B,R,b,A,T,t,C,S,D₀,V₀,z₀,I₀,J₀,σ,u,w,K,H,z,D,V,F,I,J,h,g,Λ,Δ,X,χ,Y,L,o,δ,j) →
        namedCharge_sat_l(w,I₀,J₀,C,D,V,z,u) ∧
        (∀ v, nmap_sat_l(Φ,σ,v) → namedAgreement_sat_l(I₀,J₀,C,v,j,u)) ∧
        sameHits_sat_l(B,R,b,σ,I₀,J₀,C,u,l,j) ∧
        liftFloor_sat_l(w,B,R,b,σ,I₀,J₀,C,u,D,δ,X,χ,Φ)⟫

include onto in
theoremₛ random_lift : RandomLift_d pairs := by
  intro w P B R b K₀ H₀ z₀ A T t W C S c f D₀ V₀ F₀ E k Ψ Φ I₀ J₀ hw py bs stage part
  obtain_dep ⟨l,sec⟩ := stage_columns_section Z stage bs part
  refine ⟨l,sec,?_⟩
  intro K H z D V F I J h g Λ Δ X χ Y L o δ j σ ready col nt
  refine ⟨state_lift Z hw py enum onto stage nt ready part,?_⟩
  intro u lift
  exact ⟨lift_charge Z hw py enum onto stage nt part lift,
    fun _ map => lift_agreement Z hw py enum onto stage nt part sec map lift,
    state_lift_hits Z hw py enum onto stage nt part sec col lift,
    lift_floor Z hw py enum onto stage nt part lift⟩

def randomLift : Sentence := ⟨randomLift_m,randomLift_m_freeClosed⟩

theoremₛ derives_randomLift : Derives ZFC randomLift := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (randomLift_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (random_lift z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
