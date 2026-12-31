import Formalizations.UniversalNull.ForceExpectation
import Formalizations.UniversalNull.ActualLive
import Formalizations.UniversalNull.ForceChange
import Formalizations.UniversalNull.ExpectedSections

/-! The same finite threshold comparisons apply both to section integrals and to forced charges. The resulting expectation is independent of the representing panel. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)
variable (cuts : DigitCuts_d pairs w B S z T x n.val V)
    (pan : Panel_d pairs B S z J F)
    (col : Column_d pairs w J F T x f)
    (cost : Charge_d pairs w B S z σ)
    (paid : Profile_d pairs w n.val h)
    (read : ∀ i r, ent i r h ↔ ∃ v, ent i v V ∧ ent v r σ)
open Forest Insertion
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
open RandomInput Samples.Disintegration YesMetaZFC.SetTheory.InnerModel
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
attribute [local simp] ck_force_at_closed_l

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))

set_predicate BoundedTower_d / boundedTower_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪(∀ w B S z σ T x r, Formula.satisfies_isOmega_iff(w) →
      charge_sat_l(w,B,S,z,σ) → (∀ n ∈ w, ∃ V, digitCuts_sat_l(w,B,S,z,T,x,n,V)) →
      expected_sat_l(w,B,S,z,σ,T,x,r) →
      expectationPersists_sat_l(w,B,S,z,σ,T,x,r) ∧
      (∀ s, expected_sat_l(w,B,S,z,σ,T,x,s) → valueEq_sat_l(r,s)) ∧
      ∀ s, blended_sat_l(w,B,S,z,σ,T,x,s) → valueEq_sat_l(s,r)) ∧
    (∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X,
      Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
      actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) →
      ∀ x ∈ D, (∀ n ∈ w, ∃ V, digitCuts_sat_l(w,K,H,z,X,x,n,V)) ∧
        ∀ σ u r, sectionIntegral_sat_l(w,K,H,z,σ,X,u) → entry_sat_l(x,r,u) →
          expected_sat_l(w,K,H,z,σ,X,x,r)) ∧
    ∀ w D R b B S z A V o g t f, Formula.satisfies_isOmega_iff(w) →
      cond_order_sat_l(D,R,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,R)) →
      regular_sat_l(D,R,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
      namedCharge_sat_l(w,D,R,b,A,V,o,t) → charge_sat_l(w,A,V,o,f) →
      integratesTo_sat_l(w,D,R,b,B,S,z,A,V,o,g,t,f) →
      ∃ T, truthDigits_sat_l(w,D,R,b,t,A,B,T) ∧
        ∀ x ∈ A, (∀ n ∈ w, ∃ V, digitCuts_sat_l(w,B,S,z,T,x,n,V)) ∧
          ∀ r, entry_sat_l(x,r,f) → expected_sat_l(w,B,S,z,g,T,x,r)⟫
end

include onto in
theoremₛ bounded_tower : BoundedTower_d zf := by
  refine ⟨?_,?_,?_⟩
  · intro w B S z σ T x r hw cost avail est
    exact ⟨force_expectation Z hw cost enum onto avail est,
      fun _ => expected_unique Z hw cost avail est,
      fun _ blend => blend_tower Z hw cost avail blend est⟩
  · intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ Q X hw _ stage table x hx
    have real := actual_realizations Z stage table
    obtain_dep ⟨ord,_,_,reg,ba,_⟩ := stage
    have apart := separate_payoffs Z hx ord reg enum onto real
    exact ⟨fun n hn => digit_cuts Z hw ba ⟨n,hn⟩ apart,fun _ _ _ => section_expected Z hw⟩
  · intro w D R b B S z A V o g t f hw ord hb top reg ba nt cost int
    obtain_dep ⟨T,truth,exp⟩ := charge_expected Z cost int
    refine ⟨T,truth,?_⟩
    intro x hx
    have apart := separate_charge Z hx ord reg enum onto hb top nt truth
    exact ⟨fun n hn => digit_cuts Z hw ba ⟨n,hn⟩ apart,exp x⟩

def boundedTower : Sentence := ⟨boundedTower_m,boundedTower_m_freeClosed⟩

theoremₛ derives_boundedTower : Derives ZFC boundedTower := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (boundedTower_sat_l (ZFC.models_zf_l z) η).mpr (bounded_tower z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
