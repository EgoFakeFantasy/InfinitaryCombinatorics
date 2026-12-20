import InfinitaryCombinatorics.InnerModel.Tables.Statements

/-! # The two contributions to the cofinality of finite tables

The factorization by domination and countable supports is a ZFC
statement. At κ ≤ 𝔡 the support contribution is absorbed by 𝔡 under
the inclusion formula. This is part (1) of Tsaban's Theorem 3.2.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FactorLaw / factorLaw_m () in M using I :=
  ⟪∀ w N d κ D t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isFunctionSpace_iff(N,w,w) →
    Formula.satisfies_isCardinal_iff(d) → Ev_d_d(w,N,d) →
    Formula.satisfies_isCardinal_iff(κ) → w ⊆ κ →
    Formula.satisfies_isPowerSet_iff(D,κ) → Formula.satisfies_isCardinal_iff(t) →
    (RowBound(w,D,t) ↔ d ⊆ t ∧ Blocks(κ,w,t))⟫

set_predicate SmallLaw / smallLaw_m () in M using I :=
  ⟪∀ w N d, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isFunctionSpace_iff(N,w,w) →
    Formula.satisfies_isCardinal_iff(d) → Ev_d_d(w,N,d) → Product(w,d,d)⟫

end

def factorization : Sentence := ⟨factorLaw_m, factorLaw_m_freeClosed⟩
def belowDominating : Sentence := ⟨smallLaw_m, smallLaw_m_freeClosed⟩

theoremₛ factor_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence factorization ↔ FactorLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed factorization f).symm.trans
    (factorLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ small_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence belowDominating ↔ SmallLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed belowDominating f).symm.trans
    (smallLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Existence in every model, including the internal cofinality of 𝔡. -/
theoremₛ realized : ∃ w N P b d c δ, Data I w N P d c ∧ M.IsCardinal I b ∧
    Ev_b_d I w N b ∧ M.IsCofinality I δ d ∧ M.MemberSubset b δ := by
  obtain_dep ⟨w, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtainₛ N, sp := ⟪w ⟶ w⟫ using I via Z
  obtainₛ P, pow := ⟪𝒫(w)⟫ via Z
  obtain_dep ⟨c, cc⟩ := ZFC.cardinal_rep_l I C P
  obtain_dep ⟨d, cd, hd⟩ := ev_d_exists_l I C hw sp
  obtain_dep ⟨b, cb, hb⟩ := ev_b_exists_l I C hw sp
  have wd := cd.1.transitive w (ev_d_gt_omega_l I Z hw sp cd hd)
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨cd, ZF.exists_inclusionInjection Z I wd⟩
  obtain_dep ⟨δ, cf⟩ := ZF.cofinality_exists_l I Z lim
  exact ⟨w, N, P, b, d, c, δ, ⟨hw, sp, pow, cd, hd, cc⟩, cb, hb, cf,
    bounding_le_cof C hw sp cb hb hd cf⟩

theoremₛ factor : FactorLaw I := by
  intro w N d κ D t hw sp cd hd ck wk pow ct
  refine ⟨fun h => ⟨(lower C hw sp cd hd ck wk pow ct h).1,
    blocksOfRows C hw wk pow ct.1 h⟩, ?_⟩
  rintro ⟨dt, blocks⟩
  have wt := ct.1.transitive w (dt w (ev_d_gt_omega_l I Z hw sp cd hd))
  obtain_dep ⟨H, dom, size⟩ := hd.1
  exact rowsOfBlocks C hw sp wk pow ⟨ct, ZF.exists_inclusionInjection Z I wt⟩
    ⟨H, dom, transLE C size (ZF.exists_inclusionInjection Z I dt)⟩ blocks

theoremₛ small (law : InclusionLaw I) : SmallLaw I := by
  intro w N d hw sp cd hd
  apply productOfGap C law hw sp cd hd
  obtain_dep ⟨B, intv⟩ := interval_exists C d d
  refine ⟨B, intv, ZF.finite_empty_l I Z hw ?_⟩
  intro r m
  obtain_dep ⟨rd, _, dr⟩ := (intv r).mp m
  exact KP.mem_irrefl_d K r (dr r rd)

end

theoremₛ factor_derives : Derives ZFC factorization := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  exact (factor_iff_models (ZFC.models_zf_l C)).mpr (factor C)

theoremₛ inclusion_small_derives : Derives ZFC (implication inclusion belowDominating) := by
  apply Jensen.of_models (.zf .extensionality)
  intro M C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, inclusion_iff_models Z, small_iff_models Z]
  exact small C

theoremₛ small_derives : Derives noMeasurableTheory belowDominating := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_small_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ small_failure_derives :
    Derives ZFC (implication (negated belowDominating) innerMeasurable) :=
  lowerBound small_derives

end InfinitaryCombinatorics.DoddJensen.Tables
