import InfinitaryCombinatorics.InnerModel.Guessing.CountableLadders
import InfinitaryCombinatorics.InnerModel.Guessing.NativeLadderSentence
import InfinitaryCombinatorics.InnerModel.Guessing.NativeCountable

/-!
# Reading the small-continuum equivalence in the full graph universe

The internal countable-cover sentence and the full inclusion sentence
have separate readings. Only the latter is identified with pp-SSH.
-/
noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal ShelahGuessing
variable {χ : Cardinal.{u}}

def SmallContinuumLadderLaw : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ →
    (¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ)

theorem smallContinuumLadders_native_iff :
    V.{u}.SatisfiesSentence smallContinuumLadders ↔ SmallContinuumLadderLaw.{u} := by
  rw [small_continuum_ladders_iff zf]
  unfold SmallContinuumLadders SmallContinuumLadderLaw
  apply read_successors
  intro χ hc
  rw [smallContinuum_iff,localPr_iff,ladders_native_iff (aleph0_lt_aleph_one.le.trans hc)]

theorem countableLadders_native_iff :
    V.{u}.SatisfiesSentence (implication countableFormula smallContinuumLadders) ↔
      (PCF.CountableCoverFormula.{u} → SmallContinuumLadderLaw.{u}) := by
  rw [implication_iff,countable_native_iff,smallContinuumLadders_native_iff]

theorem inclusionLadders_native_iff :
    V.{u}.SatisfiesSentence (implication inclusion smallContinuumLadders) ↔
      (PCF.ShelahStrong.{u} → SmallContinuumLadderLaw.{u}) := by
  rw [implication_iff,inclusion_ssh_iff,smallContinuumLadders_native_iff]

theorem ladders_of_countable_from_derivation (cov : PCF.CountableCoverFormula.{u}) :
    SmallContinuumLadderLaw.{u} :=
  countableLadders_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc
    countable_ladders_derives) cov

theorem ladders_of_ssh_from_derivation (ssh : PCF.ShelahStrong.{u}) :
    SmallContinuumLadderLaw.{u} :=
  inclusionLadders_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc
    inclusion_ladders_derives) ssh

theorem ladders_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) :
    SmallContinuumLadderLaw.{u} :=
  smallContinuumLadders_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) small_continuum_ladders_derives)

/-- The obstruction requires both failures at the same predecessor. -/
theorem inner_measurable_of_no_ladders (hc : ℵ₁ ≤ χ)
    (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    (bad : ¬ Pr (Order.succ χ) ℵ₁) (noAD : ¬ StrongADLadders χ) :
    HasInnerMeasurable.{u} := by
  by_contra no
  exact noAD ((ladders_of_no_inner_measurable no χ hc small).mp bad)

end InfinitaryCombinatorics.DoddJensen.Guessing
