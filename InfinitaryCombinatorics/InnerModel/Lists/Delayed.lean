import InfinitaryCombinatorics.InnerModel.Guessing.Local

/-! # Local guessing from a club of late traces

The meeting hypothesis is confined to the single predecessor in the
first law. The second law is a consequence of the inclusion formula,
so it is also available by the covering theorem.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate DelayedMeetingLaw / delayedMeetingLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    HasMeeting(w,ν,χ) → LateLaw(χ,μ,ν) → LocalPr(w,μ,ν)⟫

set_predicate DelayedLaw / delayedLaw_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    LateLaw(χ,μ,ν) → LocalPr(w,μ,ν)⟫

end

def delayedMeeting : Sentence := ⟨delayedMeetingLaw_m,delayedMeetingLaw_m_freeClosed⟩
def delayed : Sentence := ⟨delayedLaw_m,delayedLaw_m_freeClosed⟩

theoremₛ delayedMeeting_iff (Z : M.Models ZF) :
    M.SatisfiesSentence delayedMeeting ↔ DelayedMeetingLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed delayedMeeting f).symm.trans
    (delayedMeetingLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ delayed_iff (Z : M.Models ZF) :
    M.SatisfiesSentence delayed ↔ DelayedLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed delayed f).symm.trans
    (delayedLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ delayedMeeting_derives : Derives ZFC delayedMeeting := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  exact (delayedMeeting_iff (ZFC.models_zf_l C)).mpr (fun _ _ _ _ => pr_of_late C)

theoremₛ delayed_of_meeting (C : M.Models ZFC)
    (meet : MeetingLaw (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))) :
    DelayedLaw (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) :=
  fun w χ _ ν hw wc cc next one => pr_of_late C hw wc cc next one
    (meet w ν χ hw one ⟨cc,wc⟩)

theoremₛ inclusion_delayed_derives : Derives ZFC (implication inclusion delayed) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff,inclusion_iff_models Z,delayed_iff Z]
  exact fun h => delayed_of_meeting C (meeting_of_countable C (countable_of_inclusion Z h))

theoremₛ delayed_derives : Derives noMeasurableTheory delayed := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  exact (delayed_iff Z).mpr (delayed_of_meeting C
    ((meeting_iff Z).mp (FirstOrderSemantics.sound_l h meeting_derives)))

theoremₛ delayed_lower_bound :
    Derives ZFC (implication (negated delayed) innerMeasurable) :=
  lowerBound delayed_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
