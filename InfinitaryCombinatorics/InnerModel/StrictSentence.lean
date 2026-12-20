import InfinitaryCombinatorics.InnerModel.StrictLower
import InfinitaryCombinatorics.InnerModel.CoverSentence

/-! # Exact four-parameter covering numbers

The lower bound is quantified over every competing family, with its own
internally chosen subfamilies. The upper bound supplies a family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate StrictValue / strictValue_m (κ θ σ t) in M using I :=
  ⟪(∃ P, Formula.satisfies_cardinalLessOrEqual_iff(P,t) ∧ StrictFamily(κ,θ,σ,P)) ∧
    ∀ Q, StrictFamily(κ,θ,σ,Q) → Formula.satisfies_cardinalLessOrEqual_iff(t,Q)⟫

set_predicate StrictLaw / strictLaw_m () in M using I :=
  ⟪∀ w κ d θ σ t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(κ) → Formula.satisfies_isCofinality_iff(d,κ) → d ∈ κ →
    Formula.satisfies_isCardinal_iff(θ) → d ∈ θ → θ ⊆ κ →
    Formula.satisfies_isCardinal_iff(σ) → OneBelow(σ) → σ ⊆ d →
    hartogs_sat_l(t,κ) → StrictValue(κ,θ,σ,t)⟫

end

def strictCovering : Sentence := ⟨strictLaw_m, strictLaw_m_freeClosed⟩

theoremₛ strictCovering_iff (Z : M.Models ZF) :
    M.SatisfiesSentence strictCovering ↔ StrictLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed strictCovering f).symm.trans
    (strictLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ strictCovering_derives : Derives noMeasurableTheory strictCovering := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (strictCovering_iff (ZFC.models_zf_l C)).mpr
  intro w κ d θ σ t hw ck cf dk _ dt tk _ one sd next
  exact ⟨strictUpper C hw no ⟨ck, d, dk, cf⟩ next tk one,
    fun _ cov => hartogsLower C next (strictLower C hw ck cf dk dt sd cov)⟩

theoremₛ strict_failure_derives :
    Derives ZFC (implication (negated strictCovering) innerMeasurable) :=
  lowerBound strictCovering_derives

end InfinitaryCombinatorics.DoddJensen
