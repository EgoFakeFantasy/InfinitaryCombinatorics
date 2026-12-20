import InfinitaryCombinatorics.InnerModel.StarLarge

/-! # The two star thresholds in arbitrary models

Strong selection uses a single list and has no covering hypothesis.
For ordinary selection the exact hypothesis needed by the obstruction
is a cofinal family of countable supports of size at most κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ N R D s t b d : M.Domain}

theoremₛ menger_iff_d (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (dc : M.IsCardinal I d) (hd : Ev_d_d I w N d) (kc : M.IsCardinal I κ)
    (ad : AdSeq I w D κ R) (tm : M.mem t w) (cov : ¬ M.mem s w → Blocks I κ w κ) :
    StarRows I w N κ R s t ↔ M.mem κ d := by
  refine ⟨fun ok => ?_, fun lt => smallMenger C hw sp ad kc.1 hd lt tm⟩
  have wd := ev_d_gt_omega_l I Z hw sp dc hd
  rcases KP.ordinal_trichotomy_l K kc.1 dc.1 with rfl | lt | gt
  · exact (notMenger C hw ⟨kc, wd⟩ sp ad cov hd (fun _ h => h) tm ok).elim
  · exact lt
  have inc := kc.1.transitive d gt
  exact (notMenger C hw ⟨kc, inc w wd⟩ sp ad cov hd inc tm ok).elim

theoremₛ hurewicz_iff_b (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (bc : M.IsCardinal I b) (hb : Ev_b_d I w N b) (kc : M.IsCardinal I κ)
    (ad : AdSeq I w D κ R) (tm : ¬ M.mem t w) (cov : ¬ M.mem s w → Blocks I κ w κ) :
    StarRows I w N κ R s t ↔ M.mem κ b := by
  refine ⟨fun ok => ?_, fun lt => smallHurewicz C hw sp ad kc.1 hb lt tm⟩
  have wb := ev_b_gt_omega_l I Z hw sp bc.1 hb
  rcases KP.ordinal_trichotomy_l K kc.1 bc.1 with rfl | lt | gt
  · exact (notHurewicz C hw ⟨kc, wb⟩ sp ad cov hb (fun _ h => h) tm ok).elim
  · exact lt
  have inc := kc.1.transitive b gt
  exact (notHurewicz C hw ⟨kc, inc w wb⟩ sp ad cov hb inc tm ok).elim

theoremₛ supportAtOmega (law : InclusionLaw I) (hw : M.IsOmega w)
    (ck : M.IsUncountableCardinal I w κ) {ν}
    (cf : M.IsCofinality I ν κ) (high : M.mem w ν) : Blocks I κ w κ := by
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber Z I κ
  have inf : M.IsInfiniteCardinal I w w :=
    ⟨ZF.omega_cardinal_l I Z hw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  exact ((law w κ w ν t hw ck inf ck.2 cf next).2 high).1

end

/- Test both ordinary properties, using the same indexed AD family.
The last natural z selects the Menger mode. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate StarLaw / starLaw_m () in M using I :=
  ⟪∀ w D N b d κ ν R z, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(D,w) → Formula.satisfies_isFunctionSpace_iff(N,w,w) →
    Formula.satisfies_isCardinal_iff(b) → Ev_b_d(w,N,b) →
    Formula.satisfies_isCardinal_iff(d) → Ev_d_d(w,N,d) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) →
    Formula.satisfies_isCofinality_iff(ν,κ) → w ∈ ν → AdSeq(w,D,κ,R) → z ∈ w →
    (StarRows(w,N,κ,R,w,z) ↔ κ ∈ d) ∧ (StarRows(w,N,κ,R,w,w) ↔ κ ∈ b)⟫

def stars : Sentence := ⟨starLaw_m, starLaw_m_freeClosed⟩

theoremₛ stars_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence stars ↔ StarLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed stars f).symm.trans
    (starLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ inclusion_stars_derives : Derives ZFC (implication inclusion stars) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, inclusion_iff_models Z, stars_iff_models Z]
  intro law w D N b d κ ν R z hw _ sp bc hb dc hd ck cf high ad zw
  have base := supportAtOmega C law hw ck cf high
  exact ⟨menger_iff_d C hw sp dc hd ck.1 ad zw (fun _ => base),
    hurewicz_iff_b C hw sp bc hb ck.1 ad (KP.mem_irrefl_d (ZF.modelsKP Z) w) (fun _ => base)⟩

theoremₛ stars_derives : Derives noMeasurableTheory stars := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_stars_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ stars_failure_derives :
    Derives ZFC (implication (negated stars) innerMeasurable) :=
  lowerBound stars_derives

end InfinitaryCombinatorics.DoddJensen
