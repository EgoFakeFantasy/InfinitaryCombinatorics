import Formalizations.UniversalNull.RowLift
import Formalizations.UniversalNull.ClosedProjection

/-! Descent of an internal name for a regular embedding between two quotients, including the test for survival on principal conditions. -/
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

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate DescentRule_d / descentRule_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ D V b U T d g C S c f t, cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    cond_order_sat_l(U,T,U) → d ∈ U → (∀ u ∈ U, entry_sat_l(u,d,T)) →
    cond_order_sat_l(C,S,C) → c ∈ C → (∀ x ∈ C, entry_sat_l(x,c,S)) →
    Insertion.projection_sat_l(U,T,D,V,g) → Insertion.projection_sat_l(C,S,D,V,f) →
    forcedRows_sat_l(D,V,b,U,T,g,C,S,f,t) →
    ∀ B O A R z X W, Forest.regular_sat_l(U,T,B,O,z) → BooleanZF.cba_sat_l(B,O,z) →
      Forest.regular_sat_l(C,S,A,R,z) → BooleanZF.cba_sat_l(A,R,z) →
      (∀ i, i ∈ X ↔ i ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,z)) →
      (∀ a, a ∈ W ↔ a ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(a,z)) →
      ∃ H F Q r L Y p I, rowDescent_sat_l(D,V,b,t,U,C,f,H) ∧
        rowLift_sat_l(U,T,d,C,S,c,B,O,A,R,z,H,F,Q,r,L,Y,X,W,p,I)⟫
end

include Z in
theoremₛ descent_rule (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    DescentRule_d zf := by
  intro D V b U T d g C S c f t od hb top ou hd high oc hc roof pg pr fr B O A R z X W
    reg alg ro big pos raw
  exact row_lift Z od oc pr hb top ou pg enum onto fr hd high hc roof reg alg ro big pos raw

def descentRule : Sentence := ⟨descentRule_m,descentRule_m_freeClosed⟩

theoremₛ derives_descentRule : Derives ZFC descentRule := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (descentRule_sat_l (ZFC.models_zf_l z) η).mpr (descent_rule z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
