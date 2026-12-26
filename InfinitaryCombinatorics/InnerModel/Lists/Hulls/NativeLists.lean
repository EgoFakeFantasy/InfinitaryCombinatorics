import InfinitaryCombinatorics.InnerModel.Lists.Hulls.ExactLists
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.NativeSuccessor
import InfinitaryCombinatorics.InnerModel.Lists.Native

/-! # Exact lists at successors in the native universe

Use the existing equivalence with the graph formula in both directions.
沿用已有图模型等价，将逐积点登记的结论读回原生序数。 -/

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

def SuccessorCoherentLists : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ < χ → CoherentLists χ

theorem successorLists_native_iff :
    V.{u}.SatisfiesSentence successorLists ↔ SuccessorCoherentLists.{u} := by
  rw [successorLists_iff zf]
  constructor
  · intro h χ hc
    exact coherentLists_iff.mp
      (h _ _ _ _ graph_omega graph_one (ordinals.into (ord_lt_ord.mpr hc))
        (ordinals.cardinal χ) (hartogs χ))
  · intro h w χ μ ν hw one nc cc next
    obtain rfl := hw.eq_l zf.1 graph_omega
    obtain rfl := unique_hartogs one graph_one
    obtain ⟨κ,rfl⟩ := initial cc
    obtain rfl := unique_hartogs next (hartogs κ)
    have hc := ord_lt_ord.mp (ordinals.lt.mp nc)
    exact coherentLists_iff.mpr (h κ hc)

theorem successor_lists_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) :
    SuccessorCoherentLists.{u} :=
  successorLists_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) successorLists_derives)

theorem inner_measurable_of_not_successor_lists {χ : Cardinal.{u}} (hc : ℵ₁ < χ)
    (fail : ¬ CoherentLists χ) : HasInnerMeasurable.{u} :=
  Classical.byContradiction fun no => fail (successor_lists_of_no_inner_measurable no χ hc)

end InfinitaryCombinatorics.DoddJensen.Guessing
