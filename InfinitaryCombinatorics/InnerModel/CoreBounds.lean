import InfinitaryCombinatorics.InnerModel.CoreCofinality
import InfinitaryCombinatorics.InnerModel.CoverSentence

/-! # Ambient sizes of cofinalities calculated in K

For every limit ordinal a, cf(a) ≤ |cfᴷ(a)| ≤ max(ℵ₁, cf(a)). All three
comparisons take place in the ambient model. The upper bound is given
against every uncountable cardinal μ at least cf(a), so the countable
case does not require the core and the ambient model to agree on ω₁.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (k : M.Models KP)

set_predicate CoreBoundsLaw / coreBoundsLaw_m () in M using (kp_pair_l k), k, k.1 :=
  ⟪∀ w a ν, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isCofinality_iff(ν,a) →
    (∃ d, CoreCofinality(w,d,a)) ∧
    ∀ d, CoreCofinality(w,d,a) →
      Formula.satisfies_cardinalLessOrEqual_iff(ν,d) ∧
      ∀ μ, (Formula.satisfies_isCardinal_iff(μ) ∧ w ∈ μ) → ν ⊆ μ →
        Formula.satisfies_cardinalLessOrEqual_iff(d,μ)⟫

set_predicate CoreSuccessorsLaw / coreSuccessorsLaw_m () in M using (kp_pair_l k), k, k.1 :=
  ⟪∀ w κ ν t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(κ) → Formula.satisfies_isCofinality_iff(ν,κ) →
    ν ∈ κ → hartogs_sat_l(t,κ) →
    (∃ d ∈ κ, CoreCofinality(w,d,κ)) ∧ CoreHartogs(w,t,κ)⟫

end

section
variable (Z : M.Models ZF) {w a d ν : M.Domain} (hw : M.IsOmega w)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw

include hw in
theoremₛ coreCofinality_exists (lim : M.IsLimitOrdinal a) :
    ∃ d, CoreCofinality k w d a := by
  let x : D.Domain := ⟨a, dj_core_ordinal_l Z _ lim.1⟩
  have im := dj_core_inner_l Z w
  have lx := (KP.kp_limit_image_l (ZF.modelsKP W) k Subtype.val im.inj im.full (a := x)).mpr lim
  obtain_dep ⟨b, co⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP W)) W lx
  exact ⟨b.val, (coreCofinality_iff Z hw).mpr co⟩

theoremₛ ambientCofinality_lower (cf : M.IsCofinality I ν a) (h : CoreCofinality k w d a) :
    M.CardinalLessOrEqual I ν d := by
  obtain_dep ⟨Y, co, _, _, _, yd⟩ := h.2.1
  obtain_dep ⟨_, ny⟩ := cofinalIndex_le I Z cf co
  exact ZF.exists_compositionInjection Z I ny yd

end

section
variable (C : M.Models ZFC) {w a d ν μ : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega w) (no : ¬ Im_measurable_d Z)
local_alias "D" => dj_core_model_l Z w
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw no

/-- Cover the actual range of a cofinal sequence. The cover is in K and
cofinal in a, but its size is controlled by an injection in the ambient model. -/
theoremₛ coreCofinalCover (cf : M.IsCofinality I ν a)
    (card : M.IsUncountableCardinal I w μ) (le : M.MemberSubset ν μ) :
    ∃ Y, Dj_core_d k w Y ∧ M.IsCofinalSubset Y a ∧ M.CardinalLessOrEqual I Y μ := by
  obtain_dep ⟨X, co, _, xn⟩ := cofinalWitness I Z cf
  obtain_dep ⟨_, nm⟩ := ZF.exists_inclusionInjection Z I le
  have cov := dj_cover_l C hw no card co.1.1 co.2.1 (ZF.exists_compositionInjection Z I xn nm)
  obtain_dep ⟨Y, cy, xy, ya, ym⟩ := cov.shrink_l Z hw (dj_core_ordinal_l Z _ co.1.1) co.2.1
  refine ⟨Y, cy, ⟨co.1, ya, fun z => ⟨fun za => ?_, ?_⟩⟩, ym⟩
  · obtain_dep ⟨x, xx, zx⟩ := (co.2.2 z).mp za
    exact ⟨x, xy _ xx, zx⟩
  · rintro ⟨y, yy, zy⟩
    exact co.1.1.transitive y (ya y yy) z zy

theoremₛ ambientCofinality_upper (cf : M.IsCofinality I ν a) (h : CoreCofinality k w d a)
    (card : M.IsUncountableCardinal I w μ) (le : M.MemberSubset ν μ) :
    M.CardinalLessOrEqual I d μ := by
  obtain_dep ⟨Y, cy, co, _, ym⟩ := coreCofinalCover C hw no cf card le
  let x : D.Domain := ⟨a, dj_core_ordinal_l Z _ co.1.1⟩
  let b : D.Domain := ⟨d, dj_core_ordinal_l Z _ h.1⟩
  let y : D.Domain := ⟨Y, cy⟩
  have inner := (coreCofinality_iff Z hw (d := b) (a := x)).mp h
  have hit := (coreCofinalSubset_iff Z hw (Y := y) (a := x)).mp co
  obtain_dep ⟨_, by'⟩ := cofinalIndex_le J W inner hit
  have im := dj_core_inner_l Z w
  exact ZF.exists_compositionInjection Z I
    (KP.kp_injection_image_l l k Subtype.val im.inj im.full by') ym

/-- For a regular cardinal of K, an ambient size above ℵ₁ rules out
a drop in cofinality below that size. Here i is the ambient ω₁. -/
theoremₛ coreRegularSize {x : D.Domain} {i : M.Domain}
    (hi : M.IsHartogsNumber I i w) (large : ¬ M.CardinalLessOrEqual I x.val i)
    (reg : D.IsRegularCardinal J x) (cf : M.IsCofinality I ν x.val) :
    M.CardinalLessOrEqual I x.val ν ∧ M.CardinalLessOrEqual I ν x.val := by
  have h := (coreCofinality_iff Z hw).mpr reg
  refine ⟨?_, ambientCofinality_lower Z cf h⟩
  have wi := (hi.2 w (hw.isOrdinal k)).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  rcases KP.ordinal_trichotomy_l k hi.1 cf.isCardinal.1 with eq | lt | gt
  · exact ambientCofinality_upper C hw no cf h ⟨cf.isCardinal, eq ▸ wi⟩ (fun _ h => h)
  · exact ambientCofinality_upper C hw no cf h
      ⟨cf.isCardinal, cf.isCardinal.1.transitive i lt w wi⟩ (fun _ h => h)
  · exact (large (ambientCofinality_upper C hw no cf h
      ⟨hi.isCardinal Z I, wi⟩ (hi.1.transitive ν gt))).elim

end

/-- Cofinalities in K compared to ambient cofinalities at all limit ordinals. -/
def coreBounds : Sentence := ⟨coreBoundsLaw_m, coreBoundsLaw_m_freeClosed⟩

/-- At each ambient singular cardinal, K sees singularity and has
the very same Hartogs number. -/
def coreSuccessors : Sentence := ⟨coreSuccessorsLaw_m, coreSuccessorsLaw_m_freeClosed⟩

theoremₛ coreBounds_iff (Z : M.Models ZF) :
    M.SatisfiesSentence coreBounds ↔ CoreBoundsLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed coreBounds f).symm.trans
    (coreBoundsLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ coreSuccessors_iff (Z : M.Models ZF) :
    M.SatisfiesSentence coreSuccessors ↔ CoreSuccessorsLaw (ZF.modelsKP Z) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed coreSuccessors f).symm.trans
    (coreSuccessorsLaw_sat_l (ZF.modelsKP Z) (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ coreBounds_derives : Derives noMeasurableTheory coreBounds := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  apply (coreBounds_iff Z).mpr
  intro w a ν hw cf
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  exact ⟨coreCofinality_exists Z hw seq.isLimitOrdinal,
    fun _ inner => ⟨ambientCofinality_lower Z cf inner,
      fun _ card le => ambientCofinality_upper C hw no cf inner card le⟩⟩

theoremₛ coreSuccessors_derives : Derives noMeasurableTheory coreSuccessors := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  apply (coreSuccessors_iff Z).mpr
  intro w κ ν t hw ck cf nk next
  let a : (dj_core_model_l Z w).Domain := ⟨κ, dj_core_ordinal_l Z _ ck.1⟩
  let b : (dj_core_model_l Z w).Domain := ⟨t, dj_core_ordinal_l Z _ next.1⟩
  have sing : N.IsSingularCardinal (kp_pair_l (ZF.modelsKP Z)) κ := ⟨ck, ν, nk, cf⟩
  obtain_dep ⟨d, da, hd⟩ := (dj_core_singular_l C hw no (a := a) sing).2
  exact ⟨⟨d.val, da, (coreCofinality_iff Z hw).mpr hd⟩,
    (coreHartogs_iff Z hw (a := a) (t := b)).mpr
      (dj_singular_successor_l C hw no (a := a) (t := b) sing next)⟩

theoremₛ coreBounds_failure_derives :
    Derives ZFC (implication (negated coreBounds) innerMeasurable) :=
  lowerBound coreBounds_derives

theoremₛ coreSuccessors_failure_derives :
    Derives ZFC (implication (negated coreSuccessors) innerMeasurable) :=
  lowerBound coreSuccessors_derives

end InfinitaryCombinatorics.DoddJensen
