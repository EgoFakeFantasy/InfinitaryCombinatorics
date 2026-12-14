import CountableBounds
import ReapingSentence
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ReapBound_d / reapBound_m () bound in M using I :=
  ⟪∀ w k R, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isCardinal_iff(k) →
    Formula.satisfies_cardinalLessOrEqual_iff(R, k) → reapingFamily_sat_l(w, R) →
    ∃ B, Formula.satisfies_cardinalLessOrEqual_iff(B, k) ∧ unbFamily_sat_l(w, B)⟫

set_predicate SmallValues_d / smallValues_m () bound in M using I :=
  ⟪∀ w k S R, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(k, w) →
    Formula.satisfies_cardinalLessOrEqual_iff(S, k) → splitFamily_sat_l(w, S) →
    Formula.satisfies_cardinalLessOrEqual_iff(R, k) → reapingFamily_sat_l(w, R) →
    unbLeast_sat_l(w, k) ∧ splitLeast_sat_l(w, k) ∧ reapLeast_sat_l(w, k)⟫

end

noncomputable def reapBound : Sentence := ⟨reapBound_m, reapBound_m_freeClosed⟩
noncomputable def smallValues : Sentence := ⟨smallValues_m, smallValues_m_freeClosed⟩

open Logic.FirstOrder in
private theorem extensionality : YesMetaZFC.SetTheory.Definitional.Project.Derives ZFC Axioms.extensionality := by
  have ax : fo_theory ZFC (fo_sentence Axioms.extensionality) :=
    ⟨_, .zf .extensionality, rfl⟩
  unfold YesMetaZFC.SetTheory.Definitional.Project.Derives
  simpa [Logic.FirstOrder.Formula.fromSentence, Renaming.emptyFree] using
    (Logic.FirstOrder.Derives.theory_axiom (free := []) (Γ := []) ax)

/-- ZFC proves 𝔟 ≤ 𝔯 in the family formulation, uniformly in the cardinal bound. -/
theorem derives_reapBound : Derives ZFC reapBound := by
  apply FirstOrderSemantics.complete_l extensionality
  intro N nz
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (reapBound_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
  intro w k R hw card size reap
  exact unbounded_of_reaping nz hw card.1 size reap

/-- The small-family criterion is an object theorem in the membership language. -/
theorem derives_smallValues : Derives ZFC smallValues := by
  apply FirstOrderSemantics.complete_l extensionality
  intro N nz
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (smallValues_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
  intro w k S R hw one smallS split smallR reap
  exact small_bsr nz hw one smallS split smallR reap

end Values

end InfinitaryCombinatorics.CountableSupport
