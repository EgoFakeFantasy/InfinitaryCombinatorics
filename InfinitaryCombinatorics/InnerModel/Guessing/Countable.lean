import InfinitaryCombinatorics.InnerModel.InclusionSentence

/-! # The countable instance of the inclusion sentence

This is a consequence of the full formula, specialized at the model's
own ω. There is no use of external countability.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CountableLaw / countableLaw_m () in M using I :=
  ⟪∀ w κ d t, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) →
    Formula.satisfies_isCofinality_iff(d,κ) → hartogs_sat_l(t,κ) →
    (d ⊆ w → MinimumBlocks(κ,w,t)) ∧ (w ∈ d → MinimumBlocks(κ,w,κ))⟫

def countableFormula : Sentence := ⟨countableLaw_m, countableLaw_m_freeClosed⟩

theoremₛ countable_iff (Z : M.Models ZF) :
    M.SatisfiesSentence countableFormula ↔ CountableLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed countableFormula f).symm.trans
    (countableLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ countable_of_inclusion (Z : M.Models ZF)
    (law : InclusionLaw (kp_pair_l (ZF.modelsKP Z))) :
    CountableLaw (kp_pair_l (ZF.modelsKP Z)) := by
  intro w κ d t hw ck cf next
  exact law w κ w d t hw ck ⟨ZF.omega_cardinal_l _ Z hw,
    ZF.exists_inclusionInjection Z _ (fun _ m => m)⟩ ck.2 cf next

theoremₛ inclusion_countable_derives : Derives ZFC (implication inclusion countableFormula) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  rw [implication_iff, inclusion_iff_models (ZFC.models_zf_l C), countable_iff (ZFC.models_zf_l C)]
  exact countable_of_inclusion (ZFC.models_zf_l C)

theoremₛ countable_derives : Derives noMeasurableTheory countableFormula := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_countable_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ countable_failure_derives :
    Derives ZFC (implication (negated countableFormula) innerMeasurable) :=
  lowerBound countable_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
