import Formalizations.UniversalNull.TrialFilter
import Formalizations.UniversalNull.ValuePositive
import Formalizations.UniversalNull.DenseState

/-! Every strictly positive probability on a Boolean algebra admits a
common representation up to equality of real values. In particular it
extends to any dense Boolean extension. No trial representation and no
choice of exact floor codes are assumed of the given probability. -/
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

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Represents_d / represents_m (w A R z f J I H F g) in M using K₀ :=
  ⟪panel_sat_l(A,R,z,J,F) ∧ trials_sat_l(w,J,I,H) ∧ FilterZF.maximal_sat_d(I,H) ∧
    Samples.positive_sat_l(w,A,z,H,F) ∧ probability_sat_l(w,A,R,z,g) ∧
    (∀ x s, entry_sat_l(x,s,g) → limit_sat_l(w,H,F,x,s)) ∧
    ∀ x r s, entry_sat_l(x,r,f) → entry_sat_l(x,s,g) → valueEq_sat_l(r,s)⟫

set_predicate Representation_d / representation_m () bound in M using K₀ :=
  ⟪∀ w A R z f, Formula.satisfies_isOmega_iff(w) → finiteBoolean_sat_l(A,R,z) →
    probability_sat_l(w,A,R,z,f) → ∃ J I H F g, Represents_d(w,A,R,z,f,J,I,H,F,g)⟫

set_predicate DenseProbability_d / denseProbability_m () bound in M using K₀ :=
  ⟪∀ w A R z B S t h f, Formula.satisfies_isOmega_iff(w) →
    finiteBoolean_sat_l(A,R,z) → algebra_sat_l(B,S,t) → inclusion_sat_l(A,R,z,B,S,t,h) →
    (∀ b ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(b,t) →
      ∃ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) ∧
        ∃ a, entry_sat_l(x,a,h) ∧ entry_sat_l(a,b,S)) →
    probability_sat_l(w,A,R,z,f) →
    ∃ g, probability_sat_l(w,B,S,t,g) ∧
      ∀ x y r s, entry_sat_l(x,y,h) → entry_sat_l(x,r,f) → entry_sat_l(y,s,g) →
        valueEq_sat_l(r,s)⟫
end

theoremₛ representation_in_model : Representation_d pairs := by
  intro w A R z f hw alg pr
  obtain ⟨J,F,all⟩ := copies Z w A R z
  obtainₛ I,space := ⟪U ∈ 𝒫(J) | finite_sat_l(w,U) ∧ ∃ j, j ∈ U⟫ using pairs
  obtain ⟨L,tr,base⟩ := test_filter Z hw ((boolean_iff Z).mp alg) pr all (I := I) space
  obtain ⟨H,ultra,sub⟩ := FilterZF.uf_extend_l Z hw tr.2.1 tr.2.2
  obtain ⟨P,g,pw,gn,lim⟩ := limits_exist Z hw ultra A F
  have trials : Trials_d pairs w J I H := ⟨tr.1,ultra.1,ultra.2.1⟩
  have eq x r s (xr : ent x r f) (xs : ent x s g) :=
    test_limit Z hw pr tr base ultra sub xr (lim x s xs)
  have positive : Samples.Positive_d pairs w A z H F := by
    obtain ⟨_,_,ff⟩ := pr.1
    intro x hx nz
    obtain ⟨r,_,xr⟩ := ff.2.2 x hx
    obtain ⟨s,_,xs⟩ := gn.2.2 x hx
    have hs := real_limit Z hw tr ultra (lim x s xs)
    have p := pr.2.1 x r xr
    exact nonzero_freq Z (lim x s xs) (le_positive Z hw p.1 hs (eq x r s xr xs).1 (p.2.2.2 nz))
  exact ⟨J,I,H,F,g,all.1,trials,ultra,positive,
    from_limits Z hw alg.1 all.1 trials positive ultra (fun _ h => h) pw gn lim,lim,eq⟩

theoremₛ dense_probability_in_model : DenseProbability_d pairs := by
  intro w A R z B S t h f hw alg big inc dense pr
  obtain ⟨J,I,H,F,g,panel,trials,ultra,positive,pg,lim,eq⟩ :=
    representation_in_model Z w A R z f hw alg pr
  obtain ⟨_,k,_,_,pk,_,keep⟩ := dense_extension_in_model Z w A R z B S t h J I H F H g
    hw alg.1 big inc dense panel trials positive ultra (fun _ v => v) pg lim
  exact ⟨k,pk,fun x y r s xy xr ys => eq x r s xr ((keep x y xy s).mpr ys)⟩

def representation : Sentence := ⟨representation_m,representation_m_freeClosed⟩
def denseProbability : Sentence := ⟨denseProbability_m,denseProbability_m_freeClosed⟩

theoremₛ derives_representation : Derives ZFC representation := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (representation_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (representation_in_model z)

theoremₛ derives_denseProbability : Derives ZFC denseProbability := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (denseProbability_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
    (dense_probability_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
