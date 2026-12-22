import Formalizations.UniversalNull.RandomResidualPanel

/-! A strictly positive finitely additive probability on the full random
completion, with one sample representation for all elements. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RandomProbability_d / randomProbability_m () bound in M using K₀ :=
  ⟪∀ w P D V A S z, Formula.satisfies_isOmega_iff(w) → full_sat_l(w,P,D,V) →
    Forest.regular_sat_l(D,V,A,S,z) → BooleanZF.cba_sat_l(A,S,z) →
    ∃ I L F H f, trials_sat_l(w,D,I,L) ∧ panel_sat_l(A,S,z,D,F) ∧
      Samples.positive_sat_l(w,A,z,L,F) ∧ FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧
      probability_sat_l(w,A,S,z,f) ∧ ∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,F,x,r)⟫

theoremₛ randomProbability_in_model : RandomProbability_d pairs := by
  intro w P D V A S z hw random reg alg
  obtain_dep ⟨I,L,F,tr,pan,pos⟩ := random_panel Z hw random reg alg
  obtain_dep ⟨H,f,ultra,sub,pr,lim⟩ := averaging_in_model Z w A S z D I L F hw
    (finitary Z alg) pan tr pos
  exact ⟨I,L,F,H,f,tr,pan,pos,ultra,sub,pr,lim⟩

def randomProbability : Sentence := ⟨randomProbability_m,randomProbability_m_freeClosed⟩

theoremₛ derives_randomProbability : Derives ZFC randomProbability := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (randomProbability_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (randomProbability_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
