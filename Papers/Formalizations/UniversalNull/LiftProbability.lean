import Formalizations.UniversalNull.ConditionalTable
import YesMetaZFC.SetTheory.Boolean.Adjoint

/-! The probability step in transitivity. In the model over the lower
corner, B is the completion of the intervening forcing. Pulling back the
strictly positive quotient state to old representatives gives Conditional.
The proof preserves the prescribed probability on B, including its actual
values at ambiguous endpoints of a mesh interval. -/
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

theoremₛ supports_iff (reg : Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (emb : BooleanZF.Cbh_d pairs B S z A R o L)
    (adj : BooleanZF.Badj_d pairs B S A R L x X) :
    Supports_d M A R B L x p ↔ M.mem p X := by
  constructor
  · intro h
    obtain ⟨y,hy,xy⟩ := emb.function.2.2 X adj.2.1
    exact h X adj.2.1 y hy xy ((adj.2.2 _ _ xy).mpr (alg.order.refl _ adj.2.1))
  intro px Y _ y _ rel le
  exact ((reg.2.2 X Y).mp ((adj.2.2 _ _ rel).mp le)).2.2 p px

theoremₛ supported (reg : Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (big : BooleanZF.Boolean_d pairs A R o) (emb : BooleanZF.Cbh_d pairs B S z A R o L) :
    Supported_d M D A R o B L := by
  intro x hx nz
  obtain ⟨X,proj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf emb alg big hx
  have pos : X ≠ z := by
    intro e
    have x0 := (proj.2.2 _ _ emb.zero).mpr (by rw [e]; exact alg.order.refl _ alg.bot_mem)
    exact nz (big.order.antisymm _ _ hx big.bot_mem x0 (big.bot_le x hx))
  obtain ⟨p,hp⟩ : ∃ p, M.mem p X := by
    apply Classical.byContradiction
    intro h
    exact pos (Z.1.eq_of_same_members X z fun p =>
      ⟨fun u => (h ⟨p,u⟩).elim,fun u => (reg.2.1 p u).elim⟩)
  exact ⟨p,(((reg.1 _).mp proj.2.1).1 p hp).1,(supports_iff Z reg alg emb proj).mpr hp⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate LiftProbability_d / liftProbability_m () bound in M using K₀ :=
  ⟪∀ w D V b B S z A R o L g, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    finiteBoolean_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    forcesConditional_sat_l(D,V,b,w,B,A,R,o,L) → probability_sat_l(w,B,S,z,g) →
    ∃ f, probability_sat_l(w,A,R,o,f) ∧ ∀ Y x r s, entry_sat_l(Y,x,L) →
      entry_sat_l(Y,r,g) → entry_sat_l(x,s,f) → valueEq_sat_l(r,s)⟫

theoremₛ lift_probability (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LiftProbability_d pairs := by
  intro w D V b B S z A R o L g hw ord hb top reg alg big emb force pg
  exact integrate_quotient Z ord hb top enum onto hw reg alg emb.function
    (supported Z reg alg ((boolean_iff Z).mp big) emb) force pg

def liftProbability : Sentence := ⟨liftProbability_m,liftProbability_m_freeClosed⟩

theoremₛ derives_liftProbability : Derives ZFC liftProbability := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (liftProbability_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (lift_probability z enum onto)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
