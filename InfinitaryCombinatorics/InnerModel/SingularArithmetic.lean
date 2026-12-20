import InfinitaryCombinatorics.InnerModel.PowerBound
import InfinitaryCombinatorics.InnerModel.CoverSentence

/-! # SCH as a sentence and its lower bound

In every model use the internal cofinality and the full internal
function space. The upper bound comes from covering, and the strict
lower bound from the diagonal argument in the cofinality library.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SingularPower / singularPower_m () in M using I :=
  ⟪∀ w κ d θ P F, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isInfiniteCardinal_iff(w,κ) →
    Formula.satisfies_isCofinality_iff(d,κ) → d ∈ κ →
    Formula.satisfies_isPowerSet_iff(P,d) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(κ,P) →
    hartogs_sat_l(θ,κ) → Formula.satisfies_isFunctionSpace_iff(F,d,κ) →
    Formula.satisfies_equinumerous_iff(F,θ)⟫

def schSentence : Sentence := ⟨singularPower_m, singularPower_m_freeClosed⟩

theoremₛ sch_iff (Z : M.Models ZF) :
    M.SatisfiesSentence schSentence ↔ SingularPower (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed schSentence f).symm.trans
    (singularPower_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ singularPowerOfCover (covers : CoverLaw I) : SingularPower I := by
  intro w κ d θ P F hw hk cf dk pow small next space
  change M.IsHartogsNumber I θ κ at next
  have reg := cf.isRegularCardinal Z I
  have wd := hw.subset_limitOrdinal k reg.isLimitOrdinal
  have di : M.IsInfiniteCardinal I w d :=
    ⟨reg.isCardinal, ZF.exists_inclusionInjection Z I wd⟩
  obtain_dep ⟨μ, mu, dm, mk⟩ := powerIndex C di.1 hk.1 pow small
  have wm := ordinal_down_l k (hw.isOrdinal k) mu.1.1 wd dm
  have wk := ordinal_down_l k (hw.isOrdinal k) hk.1.1 wd dk
  have kt := (next.2 _ hk.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := κ) (fun _ h => h))
  have mt := next.1.transitive κ kt μ mk
  have ti : M.IsInfiniteCardinal I w θ :=
    ⟨next.isCardinal Z I, ZF.exists_inclusionInjection Z I
      (next.1.transitive w (next.1.transitive μ mt w wm))⟩
  have cover := covers w κ μ θ hw ⟨hk.1, wk⟩ ⟨mu.1, wm⟩ mk next
  have upper := functionBound C hw di ti mu dm mt pow space cover
  obtain_dep ⟨b, rep⟩ := ZFC.cardinal_rep_l I C F
  have exp : M.IsCardinalExponentiation I b κ d :=
    ⟨κ, d, F, ⟨hk.1, Structure.Equinumerous.refl Z I κ⟩,
      ⟨di.1, Structure.Equinumerous.refl Z I d⟩, space, rep⟩
  have lower := cf.cardinalLess_exponentiation Z I hk.1 exp
  have sub : M.MemberSubset θ b := by
    rcases KP.ordinal_trichotomy_l k next.1 rep.1.1 with e | tb | bt
    · exact e ▸ (show M.MemberSubset θ θ from fun _ h => h)
    · exact rep.1.1.transitive θ tb
    exact (lower.2 (ZF.equinumerous_of_cardinalLessOrEqual Z I lower.1
      ((next.2 b rep.1.1).mp bt))).elim
  obtainₛ _, inc := ⟪θ ↪ b⟫ using I via sub
  obtain ⟨_, bij⟩ := rep.2
  exact ZF.equinumerous_of_cardinalLessOrEqual Z I upper
    (ZF.exists_compositionInjection Z I inc bij.1)

end

theoremₛ covering_sch_derives : Derives ZFC (implication covering schSentence) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  rw [implication_iff, covering_iff (ZFC.models_zf_l C), sch_iff (ZFC.models_zf_l C)]
  exact singularPowerOfCover C

theoremₛ sch_derives : Derives noMeasurableTheory schSentence := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C covering_sch_derives)
    (FirstOrderSemantics.sound_l h covering_derives)

theoremₛ sch_failure_derives :
    Derives ZFC (implication (negated schSentence) innerMeasurable) :=
  lowerBound sch_derives

end InfinitaryCombinatorics.DoddJensen
