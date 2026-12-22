import Formalizations.UniversalNull.FiniteState
import Formalizations.UniversalNull.ValuePositive

/-! Finite additivity without strict positivity. Individual components of the sampler mixture can have a nontrivial kernel. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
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

variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Charge_d / charge_m (w A R z f) in M using I₀ :=
  ⟪(∃ P, Formula.satisfies_isFunctionSpace_iff(P,w,w) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,A,P)) ∧
    (∀ x r, entry_sat_l(x,r,f) → unitReal_sat_l(w,r) ∧
      (Formula.satisfies_extensionalEq_iff_eq(x,z) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_isEmpty_iff(k)) ∧
      ((∀ a ∈ A, entry_sat_l(a,x,R)) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_extensionalEq_iff_eq(k,n))) ∧
    ∀ x y c r s t, entry_sat_l(x,r,f) → entry_sat_l(y,s,f) → entry_sat_l(c,t,f) →
      BooleanZF.meet_sat_d(A,R,x,y,z) → BooleanZF.join_sat_d(A,R,x,y,c) →
      realSum_sat_l(w,r,s,t)⟫

theoremₛ charge_of_price (pr : Probability_d pairs w A R z f) : Charge_d pairs w A R z f :=
  ⟨pr.1,fun _ _ xr => ⟨(pr.2.1 _ _ xr).1,(pr.2.1 _ _ xr).2.1,(pr.2.1 _ _ xr).2.2.1⟩,pr.2.2⟩

theoremₛ price_of_charge (ch : Charge_d pairs w A R z f)
    (pos : ∀ x r, ent x r f → x ≠ z → NonzeroValue_d M r) : Probability_d pairs w A R z f :=
  ⟨ch.1,fun _ _ xr => ⟨(ch.2.1 _ _ xr).1,(ch.2.1 _ _ xr).2.1,(ch.2.1 _ _ xr).2.2,
    pos _ _ xr⟩,ch.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
