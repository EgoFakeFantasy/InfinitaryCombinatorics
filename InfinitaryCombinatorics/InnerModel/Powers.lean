import InfinitaryCombinatorics.InnerModel.PowerLower

/-! # Exact power arithmetic for any two infinite cardinals μ < κ

No hypothesis on the value of 2^μ. The maximum is expressed by
injections in both lower directions and one of the two upper bounds.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate MaxSize / maxSize_m (F t P) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(t,F) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(P,F) ∧
    (Formula.satisfies_cardinalLessOrEqual_iff(F,t) ∨
      Formula.satisfies_cardinalLessOrEqual_iff(F,P))⟫

set_predicate PowerLaw / powerLaw_m () in M using I :=
  ⟪∀ w κ μ d t P F, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) →
    Formula.satisfies_isInfiniteCardinal_iff(w,μ) → μ ∈ κ →
    Formula.satisfies_isCofinality_iff(d,κ) → hartogs_sat_l(t,κ) →
    Formula.satisfies_isPowerSet_iff(P,μ) → Formula.satisfies_isFunctionSpace_iff(F,μ,κ) →
    (d ⊆ μ → MaxSize(F,t,P)) ∧ (μ ∈ d → MaxSize(F,κ,P))⟫

end

def powers : Sentence := ⟨powerLaw_m, powerLaw_m_freeClosed⟩

theoremₛ powers_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence powers ↔ PowerLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed powers f).symm.trans
    (powerLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ μ θ P F : M.Domain}

theoremₛ exactPower (hw : M.IsOmega w) (wk : M.MemberSubset w κ)
    (hm : M.IsInfiniteCardinal I w μ) (mk : M.mem μ κ)
    (ct : M.IsCardinal I θ) (kt : M.MemberSubset κ θ)
    (pow : M.IsPowerSetOf P μ) (space : M.IsFunctionSpace I F μ κ)
    (minimum : MinimumBlocks I κ μ θ) : MaxSize I F θ P := by
  refine ⟨rangesLower C hm.1 mk space minimum, binaryLower C hw wk pow space, ?_⟩
  by_cases small : M.CardinalLessOrEqual I P θ
  · have inf : M.IsInfiniteCardinal I w θ :=
      ⟨ct, ZF.exists_inclusionInjection Z I (fun i hi => kt i (wk i hi))⟩
    exact Or.inl (functionBoundOfBlocks C hw hm inf hm.1 (fun _ h => h)
      (ZF.cardinalLess_powerSet Z I pow).1 small pow space minimum.1)
  obtain_dep ⟨b, cb, eq⟩ := ZFC.cardinal_rep_l I C P
  have sub : M.MemberSubset θ b := by
    rcases KP.ordinal_trichotomy_l K ct.1 cb.1 with e | tb | bt
    · exact e ▸ fun _ m => m
    · exact cb.1.transitive θ tb
    obtain_dep ⟨_, pb⟩ := eq.symm Z I
    exact (small (transLE C ⟨_, pb.1⟩ (ZF.exists_inclusionInjection Z I
      (ct.1.transitive b bt)))).elim
  obtainₛ _, inc := ⟪κ ↪ b⟫ using I via (fun i m => sub i (kt i m))
  obtain_dep ⟨_, bp⟩ := eq
  obtain_dep ⟨_, kp⟩ := ZF.exists_compositionInjection Z I inc bp.1
  obtainₛ H, allMaps := ⟪μ ⟶ P⟫ using I via Z
  obtain_dep ⟨_, idm⟩ := Structure.Equinumerous.refl Z I μ
  exact Or.inr (transLE C (ZF.exists_functionSpaceTransportInjection Z I space allMaps idm kp)
    (ZF.power_function_bound_l I Z hw hm ⟨_, idm.1⟩ pow allMaps))

theoremₛ powerOfInclusion (h : InclusionLaw I) : PowerLaw I := by
  intro w k m d t P F hw ck hm mk cf next pow space
  have next : M.IsHartogsNumber I t k := next
  have law := h w k m d t hw ck hm mk cf next
  have wk := ck.1.1.transitive w ck.2
  have kt := (next.2 k ck.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := k) (fun _ m => m))
  exact ⟨fun le => exactPower C hw wk hm mk (next.isCardinal Z I)
    (next.1.transitive k kt) pow space (law.1 le),
    fun lt => exactPower C hw wk hm mk ck.1 (fun _ m => m) pow space (law.2 lt)⟩

end

theoremₛ inclusion_powers_derives : Derives ZFC (implication inclusion powers) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, inclusion_iff_models Z, powers_iff_models Z]
  exact powerOfInclusion C

theoremₛ powers_derives : Derives noMeasurableTheory powers := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_powers_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ powers_failure_derives : Derives ZFC (implication (negated powers) innerMeasurable) :=
  lowerBound powers_derives

end InfinitaryCombinatorics.DoddJensen
