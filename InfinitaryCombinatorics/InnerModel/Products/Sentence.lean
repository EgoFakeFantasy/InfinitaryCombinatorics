import InfinitaryCombinatorics.InnerModel.Products.Scale

/-! # True cofinality for the given regular products

The sentence asks for an increasing strictly cofinal sequence and for
a strict upper bound on every family of size at most μ. Labels are
cofinal, so no section can be strictly below itself on a label tail.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TailLaw / tailLaw_m () in M using I :=
  ⟪∀ w μ δ θ X a, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(μ) → Formula.satisfies_isCofinality_iff(δ,μ) →
    δ ∈ μ → hartogs_sat_l(θ,μ) → Smaller(X,μ) →
    Labels(w,μ,X,a) → Unbounded(μ,a) → Value(μ,X,a,θ)⟫

def tails : Sentence := ⟨tailLaw_m, tailLaw_m_freeClosed⟩

theoremₛ tails_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence tails ↔ TailLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed tails f).symm.trans
    (tailLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ inclusion_tails_derives : Derives ZFC (implication inclusion tails) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, inclusion_iff_models Z, tails_iff_models Z]
  intro law w μ δ θ X a hw cm cf dm next small lab _
  exact valueOfInclusion C law hw cm cf dm next small lab

theoremₛ tails_derives : Derives noMeasurableTheory tails := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C inclusion_tails_derives)
    (FirstOrderSemantics.sound_l h inclusion_derives)

theoremₛ tails_failure_derives : Derives ZFC (implication (negated tails) innerMeasurable) :=
  lowerBound tails_derives

end InfinitaryCombinatorics.DoddJensen.Products
