import Formalizations.UniversalNull.ForcedBooleanRead

/-! Apply to the witnesses of singleInput. The first-stage name is
chosen once, before quantifying over label names and product tests. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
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
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate EvaluatedSamples_d / evaluatedSamples_m (w P T R b D V C S B O z L F) in M using Q₀,L₀,L₀.1 :=
  ⟪∃ I r, forestRules_sat_l(D,V,C,S,B,I) ∧ name_sat_l(B,r) ∧ Birth.ruleName_sat_l(C,D,B,I,r) ∧
    ∀ t, realName_sat_l(w,T,R,b,t) → ∃ H K, decisions_sat_l(w,T,R,H,K) ∧ codesName_sat_l(w,T,R,b,t,H) ∧
      ∀ E J f g, ordinary_sat_l(T,R,T,R,E,J) → cond_order_sat_l(E,J,E) →
        projection_sat_l(E,J,T,R,f) → projection_sat_l(E,J,T,R,g) → coords_sat_l(E,f,g) →
        independent_sat_l(w,H,E,J,f,g) → mappedRead_sat_l(w,P,H,L,t,F,r,B,O,z,C)⟫

set_predicate SampleEvaluation_d / sampleEvaluation_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P T R b X D V d A J j W C S c B O z k L H F,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    cond_order_sat_l(T,R,T) → b ∈ T → (∀ p ∈ T, entry_sat_l(p,b,R)) →
    system_sat_l(w,P,X,T,R,b,D,V) → cond_order_sat_l(D,V,D) →
    factorNames_sat_l(D,V,A,J,j) → two_step_sat_l(D,V,D,d,A,J,W,C,S) →
    cond_order_sat_l(C,S,C) → c ∈ C → (∀ x ∈ C, entry_sat_l(x,c,S)) →
    regular_sat_l(C,S,B,O,z) → BooleanZF.cba_sat_l(B,O,z) → evaluates_sat_l(w,P,D,V,d,A,C,B,k,L) →
    labelTable_sat_l(w,P,T,R,D,V,d,A,k,C,H) → occurrences_sat_l(T,R,C,S,H) →
    Formula.satisfies_isFunctionFromTo_iff(F,T,B) →
    (∀ p U, entry_sat_l(p,U,F) ↔ p ∈ T ∧ eventClosure_sat_l(C,S,H,p,U)) →
    EvaluatedSamples_d(w,P,T,R,b,D,V,C,S,B,O,z,L,F)⟫
end

theoremₛ sample_evaluation (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    SampleEvaluation_d zf := by
  intro w P T R b X D V d A J j W C S c B O z k L H F hw py src hb top sys ord
    names step dst hc great reg alg ev table occ ff read
  obtain_dep ⟨I,r,rules,nr,name⟩ := forest_rules Z reg D V
  refine ⟨I,r,rules,nr,name,?_⟩
  intro t real
  obtain_dep ⟨H₁,H₀,dec,code⟩ := template_bits Z enum onto src hb top real.1 w
  refine ⟨H₁,H₀,dec,code,?_⟩
  intro E J f g sq co left right axes force
  have bits := to_bits src dec
  have split := split_of_product Z enum onto src bits sq co left right axes
    (different_in_product Z src bits co left right force)
  exact force_boolean_read Z hw py src hb sys ord names step dst reg alg ev top table occ ff read
    rules name real bits split code enum onto hc great nr

def sampleEvaluation : Sentence := ⟨sampleEvaluation_m,sampleEvaluation_m_freeClosed⟩

theoremₛ derives_sampleEvaluation : Derives ZFC sampleEvaluation := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (sampleEvaluation_sat_l (ZFC.models_zf_l z) η).mpr (sample_evaluation z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
