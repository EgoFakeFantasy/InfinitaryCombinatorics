import InfinitaryCombinatorics.InnerModel.NativeObstruction
import InfinitaryCombinatorics.InnerModel.Lists.Native
import InfinitaryCombinatorics.PCF.RegularGuessing

/-! # What a failure of local guessing implies for the core model

The regular case uses the object-theory construction of the lists.
At a singular predecessor the obstruction retains the common tables
and the comparison witnesses, without assuming square in the core.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
open YesMetaZFC.SetTheory.Ideal
universe u

open ShelahGuessing

variable {χ : Cardinal.{u}}

theorem lists_of_regular (hr : χ.IsRegular) (ht : ℵ₁ < χ) :
    CoherentLists χ :=
  coherentLists_iff.mp (regular_lists sg_project_zfc ordinals.omega
    (ordinals.into (omega0_lt_ord.mpr (aleph0_lt_aleph_one.trans ht)))
    (ordinals.regular hr) (hartogs χ)
    (ordinals.le.mpr (omega0_lt_ord.mpr aleph0_lt_aleph_one).le)
    (ordinals.into (ord_lt_ord.mpr ht)))

theorem local_at_regular (no : ¬ HasInnerMeasurable.{u}) (hr : χ.IsRegular)
    (ht : ℵ₁ < χ) : Pr (Order.succ χ) ℵ₁ :=
  (ssh no).pr_of_lists ht.le (lists_of_regular hr ht)

theorem failure_obstruction (no : ¬ HasInnerMeasurable.{u}) (ht : ℵ₁ < χ)
    (fail : ¬ Pr (Order.succ χ) ℵ₁) :
    χ.IsSingular ∧ ¬ WeakSquare χ ∧ SquareDrop χ (Order.succ χ).ord := by
  obtain ⟨sing,_,weak,sq⟩ := (ssh no).failure_at_successor ht fail
  exact ⟨sing,weak,singularSquareDrop no χ sing sq⟩

theorem innerMeasurable_of_failure_with_agreement (ht : ℵ₁ < χ) (agree : SameSubsets χ)
    (fail : ¬ Pr (Order.succ χ) ℵ₁) : HasInnerMeasurable.{u} := by
  by_contra no
  obtain ⟨sing,_,_,sq⟩ := (ssh no).failure_at_successor ht fail
  exact sq (agree.square no sing)

theorem stage_of_failure (no : ¬ HasInnerMeasurable.{u}) (ht : ℵ₁ < χ)
    (fail : ¬ Pr (Order.succ χ) ℵ₁) {I : Type u}
    (x : I → V.{u}.Domain) (δ : Ordinal.{u}) : StageAbove x δ := by
  obtain ⟨_,_,_,_,_,_,cap⟩ := (failure_obstruction no ht fail).2.2
  exact cap x δ

end InfinitaryCombinatorics.DoddJensen.Guessing
