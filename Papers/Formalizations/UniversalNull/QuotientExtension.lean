import Formalizations.UniversalNull.ForcedQuotientPrice

/-! The extension step for finitely additive states, with no prescribed
way to represent or sample the input state. The forcing D has a top b and
B = RO(D). The quotient is taken over the actual D-generic filter. -/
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
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate QuotientExtension_d / quotientExtension_m () bound in M using K₀ :=
  ⟪∀ w D V b B S z A R o L g, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    BooleanZF.cba_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    (∀ Y W y, entry_sat_l(Y,y,L) → entry_sat_l(W,y,L) → Formula.satisfies_extensionalEq_iff_eq(Y,W)) →
    forcesQuotient_sat_l(D,V,b,w,B,A,R,o,L) → probability_sat_l(w,B,S,z,g) →
    ∃ f, probability_sat_l(w,A,R,o,f) ∧ ∀ Y x r s, entry_sat_l(Y,x,L) →
      entry_sat_l(Y,r,g) → entry_sat_l(x,s,f) → valueEq_sat_l(r,s)⟫

theoremₛ quotient_extension (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    QuotientExtension_d pairs := by
  intro w D V b B S z A R o L g hw ord hb top reg alg big emb mono force pg
  exact lift_probability Z enum onto w D V b B S z A R o L g hw ord hb top reg alg
    ((boolean_iff Z).mpr big.toBoolean_d) emb
    (force_conditional Z ord reg alg big emb mono enum onto hw hb top force) pg

def quotientExtension : Sentence := ⟨quotientExtension_m,quotientExtension_m_freeClosed⟩

theoremₛ derives_quotientExtension : Derives ZFC quotientExtension := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (quotientExtension_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (quotient_extension z enum onto)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
