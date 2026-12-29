import InfinitaryCombinatorics.InnerModel.Guessing.NativeCountableLadders
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.NativeSuccessor

/-!
# An inner-model lower bound from strong AD ladders

Above the first uncountable predecessor, the Dodd–Jensen successor
theorem supplies local Pr. Combine it in the very same model with the
small-continuum equivalence. The strict lower bound on χ is essential
to this application of the successor theorem.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Constructible.Universe
open YesMetaZFC.Model.SmallGraph Cardinal Ordinal ShelahGuessing
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate NoHighLadders / noHighLadders_m () in M using I :=
  ⟪∀ w χ μ ν, Formula.satisfies_isOmega_iff(w) → w ∈ χ →
    Formula.satisfies_isCardinal_iff(χ) → hartogs_sat_l(μ,χ) → hartogs_sat_l(ν,w) →
    ν ∈ χ → SmallContinuum(w,μ) → ¬ ObjectLadders(w,ν,μ)⟫

def noHighLadders : Sentence := ⟨noHighLadders_m,noHighLadders_m_freeClosed⟩

theoremₛ noHighLadders_iff (Z : M.Models ZF) :
    M.SatisfiesSentence noHighLadders ↔ NoHighLadders (kp_pair_l (ZF.modelsKP Z)) := by
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  exact (readClosed noHighLadders f).symm.trans
    (noHighLadders_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 (⟨Fin.elim0,f⟩ : Env M 0))

theoremₛ no_high_ladders_derives : Derives noMeasurableTheory noHighLadders := by
  apply Jensen.of_models (.inr (.zf .extensionality))
  intro M h
  obtain_dep ⟨C,_⟩ := models_iff.mp h
  let Z := ZFC.models_zf_l C
  have pos := (successorLocal_iff Z).mp (FirstOrderSemantics.sound_l h successorPr_derives)
  have law := (small_continuum_ladders_iff Z).mp
    (FirstOrderSemantics.sound_l h small_continuum_ladders_derives)
  apply (noHighLadders_iff Z).mpr
  intro w χ μ ν hw wc cc next one nc small ad
  exact (law w χ μ ν hw wc cc next one small).mpr ad (pos w χ μ ν hw one nc cc next)

theoremₛ high_ladders_lower_bound :
    Derives ZFC (implication (negated noHighLadders) innerMeasurable) :=
  lowerBound no_high_ladders_derives

theorem noHighLadders_native_iff :
    V.{u}.SatisfiesSentence noHighLadders ↔
      ∀ χ : Cardinal.{u}, ℵ₁ < χ → 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ →
        ¬ StrongADLadders χ := by
  rw [noHighLadders_iff zf]
  unfold NoHighLadders
  refine Iff.trans (show _ ↔ ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → ℵ₁ < χ →
    2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ → ¬ StrongADLadders χ from ?_)
    ⟨fun h χ hc => h χ hc.le hc,fun h χ _ hc => h χ hc⟩
  apply read_successors
  intro χ hc
  rw [ordinals.lt,ord_lt_ord,smallContinuum_iff,
    ladders_native_iff (aleph0_lt_aleph_one.le.trans hc)]

theorem high_ladders_bound_native_iff :
    V.{u}.SatisfiesSentence (implication (negated noHighLadders) innerMeasurable) ↔
      ((∃ χ : Cardinal.{u}, ℵ₁ < χ ∧ 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ ∧
        StrongADLadders χ) → HasInnerMeasurable.{u}) := by
  rw [implication_iff,negated_iff,noHighLadders_native_iff,← hasInnerMeasurable_iff]
  simp only [not_forall,not_not,exists_prop]

theorem inner_measurable_of_ladders {χ : Cardinal.{u}} (hc : ℵ₁ < χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) (ad : StrongADLadders χ) :
    HasInnerMeasurable.{u} :=
  high_ladders_bound_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc high_ladders_lower_bound) ⟨χ,hc,small,ad⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
