import InfinitaryCombinatorics.InnerModel.Spectrum.GammaSentence
import InfinitaryCombinatorics.InnerModel.StrictSentence

/-! # Covering and the attained pseudopower in the same object sentence

Each strict covering number is a minimum. Each pseudopower in this
range is the supremum of a singleton of represented lengths.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate EqualityLaw / equalityLaw_m () in M using I :=
  ⟪∀ w κ d θ σ t, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(κ) → Formula.satisfies_isCofinality_iff(d,κ) → d ∈ κ →
    Formula.satisfies_isCardinal_iff(θ) → d ∈ θ → θ ⊆ κ →
    Formula.satisfies_isCardinal_iff(σ) → OneBelow(σ) → σ ⊆ d →
    hartogs_sat_l(t,κ) → StrictValue(κ,θ,σ,t) ∧
      ∀ τ, Gamma(w,κ,θ,σ,τ) ↔ Formula.satisfies_extensionalEq_iff_eq(τ,t)⟫

def covPP : Sentence := ⟨equalityLaw_m, equalityLaw_m_freeClosed⟩

theoremₛ equality_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence covPP ↔ EqualityLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed covPP f).symm.trans
    (equalityLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ equality_derives :
    Derives ZFC (implication strictCovering (implication gammaSpectrum covPP)) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, implication_iff, strictCovering_iff Z, gamma_iff_models Z,
    equality_iff_models Z]
  intro cov gamma w κ d θ σ t hw ck cf dk ct dt tk cs one sd next
  refine ⟨cov w κ d θ σ t hw ck cf dk ct dt tk cs one sd next, ?_⟩
  intro τ
  exact (gamma w κ d t θ σ τ hw ck cf dk next ct tk cs).trans
    ⟨fun h => h.2.2, fun e => ⟨sd, dt, e⟩⟩

theoremₛ covPP_derives : Derives noMeasurableTheory covPP := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  have hc := (implication_iff _ _).mp (FirstOrderSemantics.sound_l C equality_derives)
    (FirstOrderSemantics.sound_l h strictCovering_derives)
  exact (implication_iff _ _).mp hc (FirstOrderSemantics.sound_l h gamma_derives)

theoremₛ covPP_failure_derives :
    Derives ZFC (implication (negated covPP) innerMeasurable) := lowerBound covPP_derives

end InfinitaryCombinatorics.DoddJensen.Spectrum
