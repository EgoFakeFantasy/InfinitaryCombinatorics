import InfinitaryCombinatorics.InnerModel.Products.Representation

/-! # The ordinary pseudopower is attained

For each cardinal bound ρ below μ we determine the full class of
represented lengths. For ρ = cf μ the class is the singleton {μ⁺},
so its supremum is μ⁺. This includes countable cofinality.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PpLaw / ppLaw_m () in M using I :=
  ⟪∀ w μ δ θ ρ τ, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isCardinal_iff(μ) → Formula.satisfies_isCofinality_iff(δ,μ) →
    δ ∈ μ → hartogs_sat_l(θ,μ) → Formula.satisfies_isCardinal_iff(ρ) → ρ ∈ μ →
    (Rep(w,μ,ρ,τ) ↔ δ ⊆ ρ ∧ Formula.satisfies_extensionalEq_iff_eq(τ,θ))⟫

def pseudopowers : Sentence := ⟨ppLaw_m, ppLaw_m_freeClosed⟩

theoremₛ pp_iff_models (Z : M.Models ZF) :
    M.SatisfiesSentence pseudopowers ↔ PpLaw (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed pseudopowers f).symm.trans
    (ppLaw_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0, f⟩ : Env M 0))

theoremₛ tails_pp_derives : Derives ZFC (implication tails pseudopowers) := by
  apply Jensen.of_models (.zf .extensionality)
  intro N C
  let Z := ZFC.models_zf_l C
  rw [implication_iff, tails_iff_models Z, pp_iff_models Z]
  intro law w μ δ θ ρ τ hw cm cf dm next cr rm
  exact rep_iff C law hw cm cf dm next cr rm

theoremₛ pp_derives : Derives noMeasurableTheory pseudopowers := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro N h
  obtain_dep ⟨C, _⟩ := models_iff.mp h
  exact (implication_iff _ _).mp (FirstOrderSemantics.sound_l C tails_pp_derives)
    (FirstOrderSemantics.sound_l h tails_derives)

theoremₛ pp_failure_derives :
    Derives ZFC (implication (negated pseudopowers) innerMeasurable) :=
  lowerBound pp_derives

end InfinitaryCombinatorics.DoddJensen.Products
