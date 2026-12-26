import InfinitaryCombinatorics.InnerModel.Guessing.Local

/-! # Object-language consequences of the local construction

The first sentence only assumes a meeting family at the predecessor
in question. The second is the corresponding uniform consequence of
the countable cover formula. Both allow a supplied list at a singular χ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ListOrRegular / listOrRegular_m (χ μ ν) in M using I :=
  ⟪ListLaw(χ,μ,ν) ∨ (Formula.satisfies_isRegularCardinal_iff(χ) ∧ ν ∈ χ)⟫

set_predicate LocalWithMeeting / localWithMeeting_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    HasMeeting(w,ν,χ) → ListOrRegular(χ,μ,ν) → LocalPr(w,μ,ν)⟫

set_predicate LocalLaw / localLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    ListOrRegular(χ,μ,ν) → LocalPr(w,μ,ν)⟫

end

def localWithMeeting : Sentence := ⟨localWithMeeting_m,localWithMeeting_m_freeClosed⟩
def localPrinciple : Sentence := ⟨localLaw_m,localLaw_m_freeClosed⟩

theoremₛ localWithMeeting_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localWithMeeting ↔ LocalWithMeeting (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed localWithMeeting f).symm.trans
    (localWithMeeting_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ local_iff (Z : M.Models ZF) :
    M.SatisfiesSentence localPrinciple ↔ LocalLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed localPrinciple f).symm.trans
    (localLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ local_with_meeting : LocalWithMeeting I := by
  intro w χ μ ν hw wc cc next one meet h
  rcases h with list | ⟨reg,nc⟩
  · exact pr_of_lists C hw wc cc next one meet list
  exact pr_of_regular C hw wc reg next one nc meet

theoremₛ local_of_meeting (law : MeetingLaw I) : LocalLaw I := by
  intro w χ μ ν hw wc cc next one h
  exact local_with_meeting C w χ μ ν hw wc cc next one
    (law w ν χ hw one ⟨cc,wc⟩) h

end

theoremₛ local_with_meeting_derives : Derives ZFC localWithMeeting := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (localWithMeeting_iff (ZFC.models_zf_l C)).mpr (local_with_meeting C)

theoremₛ meeting_local_derives : Derives ZFC (implication meeting localPrinciple) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,meeting_iff (ZFC.models_zf_l C),local_iff (ZFC.models_zf_l C)]
  exact local_of_meeting C

theoremₛ countable_local_derives :
    Derives ZFC (implication countableFormula localPrinciple) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,countable_iff (ZFC.models_zf_l C),local_iff (ZFC.models_zf_l C)]
  exact fun h => local_of_meeting C (meeting_of_countable C h)

theoremₛ inclusion_local_derives : Derives ZFC (implication inclusion localPrinciple) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff,inclusion_iff_models (ZFC.models_zf_l C),local_iff (ZFC.models_zf_l C)]
  exact fun h => local_of_meeting C (meeting_of_countable C
    (countable_of_inclusion (ZFC.models_zf_l C) h))

theoremₛ local_derives : Derives noMeasurableTheory localPrinciple := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C meeting_local_derives)
    (FirstOrderSemantics.sound_l h meeting_derives)

theoremₛ local_failure_derives :
    Derives ZFC (implication (negated localPrinciple) innerMeasurable) :=
  lowerBound local_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
