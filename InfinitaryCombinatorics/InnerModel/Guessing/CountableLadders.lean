import InfinitaryCombinatorics.InnerModel.Guessing.LadderSentence
import InfinitaryCombinatorics.InnerModel.Guessing.Meeting
import InfinitaryCombinatorics.InnerModel.Powers

/-!
# The ladder equivalence from countable covers and a small continuum

Everything here is internal to an arbitrary ZFC model. Apply the block
calculation at its own ω₁ and χ⁺. Neither GCH nor an external enumeration
of the model's countable sets is needed.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
universe u
variable {M : Structure.{u}}

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w ν χ μ P F : M.Domain}

theoremₛ regular_countable_power (law : CountableLaw I) (hw : M.IsOmega w)
    (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (pow : M.IsPowerSetOf P w) (space : M.IsFunctionSpace I F w μ) :
    MaxSize I F μ P := by
  have wi : M.IsInfiniteCardinal I w w :=
    ⟨ZF.omega_cardinal_l I Z hw,subset_le C (fun _ h => h)⟩
  obtain_dep ⟨t,next⟩ := ZF.exists_hartogsNumber Z I μ
  have cov := (law w μ μ t hw ⟨reg.1,wm⟩ reg next).2 wm
  exact exactPower C hw (reg.1.1.transitive w wm) wi wm reg.1 (fun _ h => h) pow space cov

theoremₛ countable_ladder_arithmetic (law : CountableLaw I) (hw : M.IsOmega w)
    (wc : M.mem w χ) (cc : M.IsCardinal I χ) (next : M.IsHartogsNumber I μ χ)
    (one : M.IsHartogsNumber I ν w) (small : SmallContinuum I w μ) :
    CountablePowers I w ν μ := by
  have wi : M.IsInfiniteCardinal I w w :=
    ⟨ZF.omega_cardinal_l I Z hw,subset_le C (fun _ h => h)⟩
  have ci : M.IsInfiniteCardinal I w χ := ⟨cc,subset_le C (cc.1.transitive w wc)⟩
  have wm := (next.2 w (hw.isOrdinal k)).mpr ci.2
  have wv := (one.2 w (hw.isOrdinal k)).mpr wi.2
  have vm := (next.2 ν one.1).mpr (subset_le C (one_le C wc cc one))
  obtain_dep ⟨P,pow,a,am,pa⟩ := small
  obtainₛ F, f := ⟪w ⟶ μ⟫ using I via Z
  obtainₛ G, g := ⟪w ⟶ ν⟫ using I via Z
  have hi := regular_countable_power C law hw wm (ZFC.hartogs_regular_l I C hw ci next) pow f
  have lo := regular_countable_power C law hw wv (ZFC.hartogs_regular_l I C hw wi one) pow g
  refine ⟨F,G,f,g,ZF.equinumerous_of_cardinalLessOrEqual Z I ?_ hi.1,?_⟩
  · exact hi.2.2.elim id (fun fp => transLE C fp
      (transLE C pa (subset_le C (next.1.transitive a am))))
  · exact lo.2.2.elim (fun gv => ⟨ν,vm,gv⟩) (fun gp => ⟨a,am,transLE C gp pa⟩)

end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SmallContinuumLadders / smallContinuumLadders_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    SmallContinuum(w,μ) → (¬ LocalPr(w,μ,ν) ↔ ObjectLadders(w,ν,μ))⟫

def smallContinuumLadders : Sentence :=
  ⟨smallContinuumLadders_m,smallContinuumLadders_m_freeClosed⟩

theoremₛ small_continuum_ladders_iff (Z : M.Models ZF) :
    M.SatisfiesSentence smallContinuumLadders ↔
      SmallContinuumLadders (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed smallContinuumLadders f).symm.trans
    (smallContinuumLadders_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ countable_ladders_derives :
    Derives ZFC (implication countableFormula smallContinuumLadders) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff,countable_iff Z,small_continuum_ladders_iff Z]
  intro law w χ μ ν hw wc cc next one small
  have meet := meeting_of_countable C law w ν χ hw one ⟨cc,wc⟩
  have equiv := object_g_iff_pr C hw wc cc next one meet
  have ci := subset_le C (cc.1.transitive w wc)
  have reg := ZFC.hartogs_regular_l _ C hw ⟨cc,ci⟩ next
  have wm := (next.2 w (hw.isOrdinal (ZF.modelsKP Z))).mpr ci
  have powers := countable_ladder_arithmetic C law hw wc cc next one small
  exact ⟨fun no => ladders_of_not_g C hw wm reg powers (fun g => no (equiv.mp g)),
    fun ad pr => ladders_not_g C hw wm reg small ad (equiv.mpr pr)⟩

theoremₛ inclusion_ladders_derives :
    Derives ZFC (implication inclusion smallContinuumLadders) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  rw [implication_iff]
  exact fun h => (implication_iff _ _).mp (FirstOrderSemantics.sound_l C countable_ladders_derives)
    ((implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_countable_derives) h)

theoremₛ small_continuum_ladders_derives :
    Derives noMeasurableTheory smallContinuumLadders := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C countable_ladders_derives)
    (FirstOrderSemantics.sound_l h countable_derives)

theoremₛ small_continuum_ladders_failure_derives :
    Derives ZFC (implication (negated smallContinuumLadders) innerMeasurable) :=
  lowerBound small_continuum_ladders_derives

end InfinitaryCombinatorics.DoddJensen.Guessing
