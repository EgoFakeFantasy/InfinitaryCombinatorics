import InfinitaryCombinatorics.InnerModel.Lists.SmallSeeds
import InfinitaryCombinatorics.InnerModel.Lists.LocalFailure

/-! # What a failure of local guessing requires of the core

Both alternatives are evaluated for the actual successor. Failure
eliminates the bounded predicate alternative for every presentation,
including the one already witnessing the drop of the L-successor.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}


section
variable (p : M.Models KP)
local_alias "I" => kp_pair_l p

set_predicate ActiveAt / activeAt_m (w χ μ) in M using p,I,p.1 :=
  ⟪BoundedLimits(μ) ∧ DropWitness(w,χ,μ) ∧ ∀ H F G, LocalCharts(w,χ,μ,H,F,G) →
    CommonStage(w,μ,H) ∧ AllOutside(χ,μ,F,G) ∧ EscapesSeeds(χ,μ,F,G)⟫

set_predicate ActiveFailureLaw / activeFailureLaw_m () in M using p,I,p.1 :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → hartogs_sat_l(ν,w) → ν ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → ¬ LocalPr(w,μ,ν) →
      (∃ d ∈ χ, Formula.satisfies_isCofinality_iff(d,χ)) ∧ ActiveAt(w,χ,μ)⟫

end

def activeFailure : Sentence := ⟨activeFailureLaw_m,activeFailureLaw_m_freeClosed⟩

theoremₛ activeFailure_iff (Z : M.Models ZF) :
    M.SatisfiesSentence activeFailure ↔ ActiveFailureLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed activeFailure f).symm.trans
    (activeFailureLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0,f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k


theoremₛ active_failure (localFail : LocalFailureLaw Z) (meet : MeetingLaw I)
    (dichotomy : MeetingDichotomyLaw k) : ActiveFailureLaw k := by
  intro w χ μ ν hw one nc cc next fail
  have wc := cc.1.transitive ν nc w (omega_one_gt C hw one)
  obtain_dep ⟨sing,_,_,_,drop⟩ := localFail w χ μ ν hw one nc cc next fail
  have bound := (dichotomy w χ μ ν hw wc cc next one (meet w ν χ hw one ⟨cc,wc⟩)).resolve_left fail
  exact ⟨sing,bound,drop,fun _ _ _ charts => escapes_all C next charts bound⟩

theoremₛ ActiveAt.excludes_seeds {w χ μ i T : M.Domain}
    (active : ActiveAt k w χ μ) (next : M.IsHartogsNumber I μ χ)
    (im : M.mem i μ) : ¬ Dj_local_seed_d k w i μ T := by
  obtain_dep ⟨H,F,G,charts,_⟩ := active.2.1
  exact no_local_seed C next charts (active.2.2 H F G charts).2.2 im

theoremₛ ActiveAt.stage {w χ μ : M.Domain} (active : ActiveAt k w χ μ) :
    ∃ Y U, Dj_local_stage_d k w μ Y U := by
  obtain_dep ⟨H,F,G,charts,_⟩ := active.2.1
  obtain_dep ⟨Y,U,cy,cu,iter,hy⟩ := (active.2.2 H F G charts).1
  exact ⟨Y,U,cy,cu,iter,fun x h => hy x ((charts.1.2.2.2.2 x).mpr h)⟩

end

theoremₛ activeFailure_of_dichotomy_derives :
    Derives noMeasurableTheory (implication meetingDichotomy activeFailure) := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  rw [implication_iff,meetingDichotomy_iff Z,activeFailure_iff Z]
  exact active_failure C
    ((localFailure_iff Z).mp (FirstOrderSemantics.sound_l h localFailure_derives))
    ((meeting_iff Z).mp (FirstOrderSemantics.sound_l h meeting_derives))

end InfinitaryCombinatorics.DoddJensen.Guessing
