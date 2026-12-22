import Formalizations.UniversalNull.SampleBlend

/-! Countably many classes detected by possibly different panels give
one positive panel and one strictly positive finitely additive probability. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate CountableBlend_d / countableBlend_m () bound in M using K₀ :=
  ⟪∀ w A R z C, Formula.satisfies_isOmega_iff(w) → algebra_sat_l(A,R,z) →
    (∀ i ∈ w, ∃ J I L F, trials_sat_l(w,J,I,L) ∧ panel_sat_l(A,R,z,J,F) ∧
      ∀ x ∈ A, entry_sat_l(i,x,C) → ∃ n ∈ w, frequent_sat_l(L,F,n,x)) →
    (∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ i ∈ w, entry_sat_l(i,x,C)) →
    ∃ J I L G H f, trials_sat_l(w,J,I,L) ∧ panel_sat_l(A,R,z,J,G) ∧
      Samples.positive_sat_l(w,A,z,L,G) ∧ FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧
      probability_sat_l(w,A,R,z,f) ∧ ∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,G,x,r)⟫

theoremₛ countableBlend_in_model : CountableBlend_d pairs := by
  intro w A R z C hw alg levels cover
  obtain_dep ⟨B,sch⟩ := schedule Z levels cover
  obtain_dep ⟨J,I,L,G,tr,panel,pos⟩ := blend Z hw sch
  obtain_dep ⟨H,f,maxi,sub,pr,lim⟩ := averaging_in_model Z w A R z J I L G hw alg panel tr pos
  exact ⟨J,I,L,G,H,f,tr,panel,pos,maxi,sub,pr,lim⟩

def countableBlend : Sentence := ⟨countableBlend_m,countableBlend_m_freeClosed⟩

theoremₛ derives_countableBlend : Derives ZFC countableBlend := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (countableBlend_sat_l I₀ z.1
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (countableBlend_in_model z)


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
