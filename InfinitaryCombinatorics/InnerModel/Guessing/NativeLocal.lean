import InfinitaryCombinatorics.InnerModel.Guessing.NativeGlobal
import InfinitaryCombinatorics.InnerModel.Guessing.LocalSentence
import InfinitaryCombinatorics.InnerModel.Lists.Native

/-! # Reading the local theorem in the full graph universe

The list alternative and the regular alternative agree separately
with their native formulations. The general alternative includes χ
singular. The regular one only applies above ω₁.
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
open Ordinal PcfProject YesMetaZFC.SetTheory.Ideal
open ShelahGuessing
variable {μ κ θ χ : Cardinal.{u}} {α : Ordinal.{u}}

theorem listOrRegular_iff (hc : ℵ₁ ≤ χ) :
    ListOrRegular (pairs zf) (ordinals.val χ.ord) (ordinals.val (Order.succ χ).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) ↔ CoherentLists χ ∨ (χ.IsRegular ∧ ℵ₁ < χ) := by
  refine or_congr coherentLists_iff (and_congr ?_ (ordinals.lt.trans ord_lt_ord))
  exact ⟨fun hr => ⟨aleph0_lt_aleph_one.le.trans hc,
    (ord_injective (ordinals.injective (cofinality_read hr))).le⟩,ordinals.regular⟩

def LocalGuessing : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → (CoherentLists χ ∨ (χ.IsRegular ∧ ℵ₁ < χ)) →
    Pr (Order.succ χ) ℵ₁

def ConditionalGuessing : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → H ℵ₁ χ →
    (CoherentLists χ ∨ (χ.IsRegular ∧ ℵ₁ < χ)) → Pr (Order.succ χ) ℵ₁

theorem localWithMeeting_native_iff :
    V.{u}.SatisfiesSentence localWithMeeting ↔ ConditionalGuessing.{u} := by
  rw [localWithMeeting_iff zf]
  constructor
  · intro h χ hc meet src
    exact localPr_iff.mp (h _ _ _ _ graph_omega
      (ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc))) (ordinals.cardinal χ)
      (hartogs χ) graph_one (hasMeeting_iff.mpr meet) ((listOrRegular_iff hc).mpr src))
  intro h w c m n hw wc cc next one meet src
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨χ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs χ)
  obtain rfl := unique_hartogs one graph_one
  have hc := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  exact localPr_iff.mpr (h χ hc (hasMeeting_iff.mp meet) ((listOrRegular_iff hc).mp src))

theorem local_native_iff :
    V.{u}.SatisfiesSentence localPrinciple ↔ LocalGuessing.{u} := by
  rw [local_iff zf]
  constructor
  · intro h χ hc src
    exact localPr_iff.mp (h _ _ _ _ graph_omega
      (ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc))) (ordinals.cardinal χ)
      (hartogs χ) graph_one ((listOrRegular_iff hc).mpr src))
  intro h w c m n hw wc cc next one src
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨χ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs χ)
  obtain rfl := unique_hartogs one graph_one
  have hc := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  exact localPr_iff.mpr (h χ hc ((listOrRegular_iff hc).mp src))

theorem conditional_from_derivation : ConditionalGuessing.{u} :=
  localWithMeeting_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc local_with_meeting_derives)

theorem local_of_ssh_from_derivation (ssh : PCF.ShelahStrong.{u}) : LocalGuessing.{u} :=
  local_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc inclusion_local_derives)
    (inclusion_ssh_iff.mpr ssh))

theorem inner_measurable_of_local_failure (h : ¬ LocalGuessing.{u}) :
    HasInnerMeasurable.{u} := by
  apply Classical.byContradiction
  intro no
  exact h (local_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) local_derives))

end InfinitaryCombinatorics.DoddJensen.Guessing
