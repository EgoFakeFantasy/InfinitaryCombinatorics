import Formalizations.UniversalNull.RandomExhaustion

/-! Strict positivity and exhaustion in the same model of ZFC. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate CellPrice_d / cellPrice_m (w P D B S z g) in M using K₀ :=
  ⟪probability_sat_l(w,B,S,z,g) ∧ exhaustive_sat_l(w,B,S,z,g) ∧
    ∃ I L H F, trials_sat_l(w,D,I,L) ∧ panel_sat_l(B,S,z,D,F) ∧
      (∀ Y ∈ D, ∀ a ∈ B, Y ∈ a → Samples.vote_sat_l(F,a,Y)) ∧
      (∀ W, W ∈ L ↔ W ⊆ I ∧ cellTail_sat_l(w,P,D,I,W)) ∧
      FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧
      ∀ a r, entry_sat_l(a,r,g) → limit_sat_l(w,H,F,a,r)⟫

set_predicate ExhaustiveProbability_d / exhaustiveProbability_m () bound in M using K₀ :=
  ⟪∀ w P D V B S z, Formula.satisfies_isOmega_iff(w) → full_sat_l(w,P,D,V) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    ∃ g, CellPrice_d(w,P,D,B,S,z,g)⟫
end

theoremₛ exhaustive_probability : ExhaustiveProbability_d pairs := by
  intro w P D V B S z hw random reg alg
  obtain ⟨I,L,F,tr,pan,pos,tail,vote⟩ := random_panel_data Z hw random reg alg
  obtain ⟨H,g,ultra,sub,pr,lim⟩ := averaging_in_model Z w B S z D I L F hw
    (Forest.finitary Z alg) pan tr pos
  refine ⟨g,pr,exhaustive_of_controlled Z hw random reg alg pr ?_,I,L,H,F,tr,pan,vote,tail,
    ultra,sub,lim⟩
  intro a X ha mx rep m cheap r k ar mk
  by_cases zero : a = z
  · exact (pr.2.1 _ _ ar).2.1 zero _ _ mk
  exact small_digit Z hw random reg pan vote tr tail ultra sub pr lim ha rep
    (positive_representative Z hw random reg zero mx rep) m cheap ar mk

def exhaustiveProbability : Sentence := ⟨exhaustiveProbability_m,exhaustiveProbability_m_freeClosed⟩

theoremₛ derives_exhaustiveProbability : Derives ZFC exhaustiveProbability := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (exhaustiveProbability_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (exhaustive_probability z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
