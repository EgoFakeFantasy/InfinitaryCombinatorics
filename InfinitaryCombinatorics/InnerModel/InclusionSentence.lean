import InfinitaryCombinatorics.InnerModel.InclusionMinimum
import InfinitaryCombinatorics.InnerModel.InclusionUpper
import InfinitaryCombinatorics.InnerModel.CoverSentence

/-! # The inclusion cofinality formula in the object language

The two implications include equality at the cofinality cutoff in
the successor branch. Use ordinal inclusion for non-strict comparisons.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate InclusionLaw / inclusionLaw_m () in M using I :=
  ⟪∀ w κ μ d t, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ∈ κ →
    Formula.satisfies_isCofinality_iff(d,κ) → hartogs_sat_l(t,κ) →
    (d ⊆ μ → MinimumBlocks(κ,μ,t)) ∧ (μ ∈ d → MinimumBlocks(κ,μ,κ))⟫

def inclusion : Sentence := ⟨inclusionLaw_m, inclusionLaw_m_freeClosed⟩

theoremₛ inclusion_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence inclusion ↔ InclusionLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed inclusion f).symm.trans
    (inclusionLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ inclusion_derives : Derives noMeasurableTheory inclusion := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (inclusion_iff_models (ZFC.models_zf_l C)).mpr
  intro w κ μ d t hw ck im mk cf next
  exact ⟨fun dm => ⟨inclusionSucc C hw no im ck mk next,
      fun _ => inclusionJump C hw ck.1 cf dm mk next⟩,
    fun md => ⟨inclusionBase C hw no im ck mk cf md,
      fun _ => inclusionLower C hw im ck mk⟩⟩

theoremₛ inclusion_failure_derives :
    Derives ZFC (implication (negated inclusion) innerMeasurable) :=
  lowerBound inclusion_derives

end InfinitaryCombinatorics.DoddJensen
