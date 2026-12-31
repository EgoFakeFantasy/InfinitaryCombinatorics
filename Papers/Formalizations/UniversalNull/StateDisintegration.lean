import Formalizations.UniversalNull.ExhaustiveMarginal
import Formalizations.UniversalNull.ForcedDisintegration

/-! A strictly positive joint state disintegrates over an exhaustive
marginal. Independence preserves the prices of the prescribed events on
the actual quotient, simultaneously for the whole ground relation P. -/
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
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate StateDisintegration_d / stateDisintegration_m () bound in M using K₀ :=
  ⟪∀ w D V b B S z A R o L g f P, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    BooleanZF.cba_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    (∀ Y W y, entry_sat_l(Y,y,L) → entry_sat_l(W,y,L) → Formula.satisfies_extensionalEq_iff_eq(Y,W)) →
    probability_sat_l(w,B,S,z,g) → exhaustive_sat_l(w,B,S,z,g) → probability_sat_l(w,A,R,o,f) →
    (∀ Y y r s, entry_sat_l(Y,y,L) → entry_sat_l(Y,r,g) → entry_sat_l(y,s,f) → valueEq_sat_l(r,s)) →
    (∀ x r, entry_sat_l(x,r,P) → x ∈ A ∧ factor_sat_l(w,B,z,L,A,R,f,x,r)) →
    forcesCoupled_sat_l(D,V,b,w,B,A,R,o,L,P)⟫

theoremₛ state_disintegration (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    StateDisintegration_d pairs := by
  intro w D V b B S z A R o L g f P hw ord hb top reg alg big emb mono pg exh pf margin wanted
  obtain ⟨J,I,H,F,h,rep⟩ := representation_in_model Z w A R o f hw
    ((boolean_iff Z).mpr big.toBoolean_d) pf
  have ex := exhaust_of_marginal Z hw pg exh emb pf margin rep
  obtain ⟨pan,tr,ultra,positive,ph,lim,eq⟩ := rep
  refine disintegrate_in_model Z enum onto w D V b B S z A R o L J I H F P hw ord hb top reg alg
    big emb mono pan tr ultra positive ex ?_
  intro x r xr
  obtain ⟨hx,fact⟩ := wanted x r xr
  refine ⟨hx,balanced_of_factor Z hw big emb mono pan tr ph lim hx ⟨fact.1,?_⟩⟩
  intro Y yb nz y d s t yy md ys dt
  obtain ⟨_,_,ff⟩ := pf.1
  obtain ⟨i,_,yi⟩ := ff.2.2 _ (emb.function.output_mem_of_pairMember yy)
  obtain ⟨j,_,dj⟩ := ff.2.2 _ md.1
  have hr := fact.1
  exact product_congr (Z := Z) hr (pf.2.1 _ _ yi).1 (pf.2.1 _ _ dj).1
    hr (ph.2.1 _ _ ys).1 (ph.2.1 _ _ dt).1 hw
    (from_near hr hr (0 : Mesh Z hw) fun _ => Near.refl _) (eq _ _ _ yi ys)
    (eq _ _ _ dj dt) (fact.2 _ yb nz _ _ _ _ yy md yi dj)

def stateDisintegration : Sentence := ⟨stateDisintegration_m,stateDisintegration_m_freeClosed⟩

theoremₛ derives_stateDisintegration : Derives ZFC stateDisintegration := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (stateDisintegration_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (state_disintegration z enum onto)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
