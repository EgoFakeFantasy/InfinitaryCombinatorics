import CHPPoint
import SmallSentences

namespace InfinitaryCombinatorics.CountableSupport.Values

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal

universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CHBase_d / chBase_m () bound in M using I :=
  ⟪∀ w k P, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(k, w) →
    Formula.satisfies_isPowerSet_iff(P, w) → Formula.satisfies_isCardinalOf_iff(k, P) →
    ∃ D, D ⊆ P ∧ pBase_sat_l(w, D)⟫

noncomputable def chBase : Sentence := ⟨chBase_m, chBase_m_freeClosed⟩

/-- ZFC proves that CH supplies a P-point base. Both the power set
and its cardinal are quantified in the object language. -/
theorem derives_chBase : Derives ZFC chBase := by
  apply FirstOrderSemantics.complete_l extensionality
  intro N nz
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (chBase_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
  intro w k P hw one power ch
  exact PPoint.of_ch nz hw one power ch

end InfinitaryCombinatorics.CountableSupport.Values
