import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Successor
import InfinitaryCombinatorics.InnerModel.Lists.NativeLocalFailure
import InfinitaryCombinatorics.InnerModel.Guessing.NativeWeak
import InfinitaryCombinatorics.InnerModel.Guessing.NativeMeeting

/-! # The two successor theorems in the native universe

Both statements are read through the same graph model. The earlier
conditional square-transfer result keeps its original signature.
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

def SuccessorWeakGuessing : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ < χ → W χ

theorem successorW_native_iff :
    V.{u}.SatisfiesSentence successorW ↔ SuccessorWeakGuessing.{u} := by
  rw [successorW_iff zf]
  constructor
  · intro h χ hc
    exact (w_native_iff (aleph0_lt_aleph_one.le.trans hc.le)).mp
      (h _ _ _ _ graph_omega graph_one (ordinals.into (ord_lt_ord.mpr hc))
        (ordinals.cardinal χ) (hartogs χ))
  · intro h w χ μ ν hw one nc cc next
    obtain rfl := hw.eq_l zf.1 graph_omega
    obtain rfl := unique_hartogs one graph_one
    obtain ⟨κ,rfl⟩ := initial cc
    obtain rfl := unique_hartogs next (hartogs κ)
    have hc := ord_lt_ord.mp (ordinals.lt.mp nc)
    exact (w_native_iff (aleph0_lt_aleph_one.le.trans hc.le)).mpr (h κ hc)

theorem successor_w_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) :
    SuccessorWeakGuessing.{u} :=
  successorW_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) successorW_derives)

theorem successor_pr_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u}) :
    SuccessorGuessing.{u} :=
  successorLocal_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) successorPr_derives)

theorem successor_g_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u})
    {χ : Cardinal.{u}} (hc : ℵ₁ < χ) : G χ :=
  (weak_to_pr_from_derivation hc.le (meeting_of_no_inner_measurable no hc.le)
    (successor_w_of_no_inner_measurable no χ hc)).1

theorem inner_measurable_of_not_successor_pr {χ : Cardinal.{u}} (hc : ℵ₁ < χ)
    (fail : ¬ Pr (Order.succ χ) ℵ₁) : HasInnerMeasurable.{u} :=
  Classical.byContradiction fun no => fail (successor_pr_of_no_inner_measurable no χ hc)

end InfinitaryCombinatorics.DoddJensen.Guessing
