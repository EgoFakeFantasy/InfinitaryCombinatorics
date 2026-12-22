import Formalizations.UniversalNull.StateLimit

/-! One name over the limiting base, agreeing with the entire directed family of prescribed states. -/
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
open Forest Insertion Samples

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LimitRule_d / limitRule_m () bound in M using I₀ :=
  ⟪∀ w U T c X R h F, Formula.satisfies_isOmega_iff(w) → cond_order_sat_l(U,T,U) →
    c ∈ U → (∀ i ∈ U, entry_sat_l(i,c,T)) → Insertion.projection_sat_l(X,R,U,T,h) →
    cond_order_sat_l(X,R,X) → stateSystem_sat_l(w,U,T,c,X,R,h,F) →
    ∃ u, namedRate_sat_l(w,U,T,c,X,R,h,u) ∧
      ∀ I v, entry_sat_l(I,v,F) → namedAgreement_sat_l(U,T,c,v,I,u)⟫

def limitRule : Sentence := ⟨limitRule_m,limitRule_m_freeClosed⟩

theoremₛ derives_limitRule : Derives ZFC limitRule := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  apply (limitRule_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr
  intro w U T c X R h F hw ou hc high ph ox sys
  exact state_limit z hw ou hc high ph ox enum onto sys

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
