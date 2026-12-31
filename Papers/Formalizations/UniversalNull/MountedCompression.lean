import Formalizations.UniversalNull.MountedRun
import Formalizations.UniversalNull.KeyInput
import Formalizations.UniversalNull.ForestCompression

/-! The installed action has the required compression estimates for every subsequent first random layer. -/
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
open Forest Insertion BooleanZF Support Prefix RandomInput

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate MountedCompression_d / mountedCompression_m () bound in M using Λ₀ :=
  ⟪∀ w P X F v L d s G R b A T t U C K Y O z e J g G' Γ Z₀,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
    cond_order_sat_l(v,L,v) → d ∈ v → (∀ p ∈ v, entry_sat_l(p,d,L)) →
    forestNames_sat_l(w,s,G,R,b,v,L,d,A,T,t) →
    two_step_sat_l(v,L,v,d,A,T,U,C,K) → cond_order_sat_l(C,K,C) →
    Forest.regular_sat_l(C,K,Y,O,z) → BooleanZF.cba_sat_l(Y,O,z) → positivePart_sat_l(Y,O,z,e,J) →
    mountedAction_sat_l(w,P,X,F,v,L,d,A,T,C,Y,O,g,G',Γ,Z₀) →
    ∀ X₃ Y₃ A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃ I₃ J₃,
      randomStage_sat_l(w,P,e,J,C,X₃,Y₃,z,A₃,T₃,b₃,W₃,C₃,K₃,c₃,f₃,D₃,V₃,F₃,E₃,L₃,Ψ₃,Φ₃) →
      positivePart_sat_l(D₃,V₃,z,I₃,J₃) →
      compresses_sat_l(w,P,e,D₃,V₃,Φ₃,Ψ₃,I₃,Γ) ∧
      compressedBase_sat_l(w,P,F,Y,O,z,e,J,C,G',Γ)⟫

theoremₛ mounted_compression (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    MountedCompression_d pairs := by
  intro w P X F v L d s G R b A T t U C K Y O z e J g G' Γ Z₀
    hw py prodX fam ord hd top names step dst reg alg pos action
    X₃ Y₃ A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃ I₃ J₃ st part
  have comp := compress_of_runs Z hw py action.2.1.1 action.2.2.2.2.1 alg pos st part
    (fun _ => mounted_run Z hw py ord hd top names enum onto prodX step dst reg fam action pos)
  exact ⟨comp,alg,pos,action.2.1,X₃,Y₃,A₃,T₃,b₃,W₃,C₃,K₃,c₃,f₃,D₃,V₃,F₃,E₃,L₃,Ψ₃,Φ₃,I₃,J₃,st,part,comp⟩

def mountedCompression : Sentence := ⟨mountedCompression_m,mountedCompression_m_freeClosed⟩

theoremₛ derives_mountedCompression : Derives ZFC mountedCompression := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (mountedCompression_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (mounted_compression z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
