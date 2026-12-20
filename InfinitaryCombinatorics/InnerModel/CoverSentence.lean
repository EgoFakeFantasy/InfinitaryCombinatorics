import InfinitaryCombinatorics.InnerModel.InnerMeasurable
import InfinitaryCombinatorics.InnerModel.CoreFamily
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.Model.SetTheory.ProjectSoundness
import Jensen

/-! # The one-block form of SSH in the language of set theory

The lower-bound statement is a ZFC derivation with the failure of the
covering sentence as antecedent. The forward result uses exactly one
additional sentence. Neither derivation assumes an external well-order
of the model. See NativeCover for the comparison with pseudopowers.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

def negated (s : Sentence) : Sentence := ⟨.neg s.formula, s.freeClosed⟩

def implication (s t : Sentence) : Sentence :=
  ⟨.imp s.formula t.formula, s.freeClosed, t.freeClosed⟩

theoremₛ readClosed (s : Sentence) (f : FreeVarId → M.Domain) :
    Formula.satisfies (⟨Fin.elim0, f⟩ : Env M 0) s.formula ↔ M.SatisfiesSentence s := by
  rw [Structure.satisfiesSentence_iff]
  exact ⟨fun h g => (Formula.closed_env_l s.formula s.freeClosed
    (ρ := ⟨Fin.elim0, f⟩) (η := ⟨Fin.elim0, g⟩) rfl).mp h, fun h => h f⟩

theoremₛ negated_iff (s : Sentence) :
    M.SatisfiesSentence (negated s) ↔ ¬ M.SatisfiesSentence s := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  rw [← readClosed _ f, ← readClosed s f]
  exact Formula.satisfies_neg_iff _ _

theoremₛ implication_iff (s t : Sentence) :
    M.SatisfiesSentence (implication s t) ↔ (M.SatisfiesSentence s → M.SatisfiesSentence t) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  rw [← readClosed _ f, ← readClosed s f, ← readClosed t f]
  exact Formula.satisfies_imp_iff _ _ _

def noMeasurableTheory : SetTheory.Theory :=
  SetTheory.Theory.insert (negated innerMeasurable) ZFC

theoremₛ models_iff :
    M.Models noMeasurableTheory ↔
      ∃ C : M.Models ZFC, ¬ Im_measurable_d (ZFC.models_zf_l C) := by
  constructor
  · intro h
    have C : M.Models ZFC := ⟨h.1, fun s hs => h.2 s (.inr hs)⟩
    exact ⟨C, fun bad => (negated_iff _).mp (h.2 _ (.inl rfl))
      ((innerMeasurable_iff (ZFC.models_zf_l C)).mpr bad)⟩
  · rintro ⟨C, no⟩
    refine ⟨C.1, fun s hs => ?_⟩
    rcases hs with rfl | hs
    · exact (negated_iff _).mpr (fun h => no ((innerMeasurable_iff (ZFC.models_zf_l C)).mp h))
    exact C.2 s hs

theoremₛ lowerBound {s : Sentence} (h : Derives noMeasurableTheory s) :
    Derives ZFC (implication (negated s) innerMeasurable) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  rw [implication_iff, negated_iff, innerMeasurable_iff (ZFC.models_zf_l C)]
  intro fail
  exact Classical.byContradiction (fun no => fail
    (FirstOrderSemantics.sound_l (models_iff.mpr ⟨C, no⟩) h))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CoverLaw / coverLaw_m () in M using I :=
  ⟪∀ w κ μ θ, Formula.satisfies_isOmega_iff(w) →
    (Formula.satisfies_isCardinal_iff(κ) ∧ w ∈ κ) →
    (Formula.satisfies_isCardinal_iff(μ) ∧ w ∈ μ) → μ ∈ κ →
    hartogs_sat_l(θ,κ) → Blocks(κ,μ,θ)⟫

/-- For every uncountable μ below κ, at most κ⁺ many μ-small
subsets of κ are cofinal under inclusion. -/
def covering : Sentence := ⟨coverLaw_m, coverLaw_m_freeClosed⟩

theoremₛ covering_iff (Z : M.Models ZF) :
    M.SatisfiesSentence covering ↔ CoverLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed covering f).symm.trans
    (coverLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ covering_derives : Derives noMeasurableTheory covering := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, no⟩ := models_iff.mp h
  apply (covering_iff (ZFC.models_zf_l C)).mpr
  intro w κ μ θ hw ck cm _ next
  exact coreBlocks C hw no ck cm next

theoremₛ covering_failure_derives :
    Derives ZFC (implication (negated covering) innerMeasurable) :=
  lowerBound covering_derives

end InfinitaryCombinatorics.DoddJensen
