import InfinitaryCombinatorics.InnerModel.Guessing.NativeSystems
import InfinitaryCombinatorics.InnerModel.Guessing.WeakSentence
import InfinitaryCombinatorics.InnerModel.Lists.NativeDelayed

/-! # Reading the closed statements on W, G and Pr

The quantifiers over the predecessor and both Hartogs numbers are
translated once and reused in the three implications below.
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

theorem read_successors {P : V.{u}.Domain → V.{u}.Domain → V.{u}.Domain → V.{u}.Domain → Prop}
    {Q : Cardinal.{u} → Prop} (read : ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ →
      (P (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
        (ordinals.val (Order.succ χ).ord) (ordinals.val (ℵ₁ : Cardinal.{u}).ord) ↔ Q χ)) :
    (∀ w c m n, V.IsOmega w → V.mem w c → V.IsCardinal (pairs zf) c →
      V.IsHartogsNumber (pairs zf) m c → V.IsHartogsNumber (pairs zf) n w → P w c m n) ↔
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → Q χ := by
  constructor
  · intro h χ hc
    exact (read χ hc).mp (h _ _ _ _ graph_omega
      (ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc))) (ordinals.cardinal χ)
      (hartogs χ) graph_one)
  intro h w c m n hw wc cc next one
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨χ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs χ)
  obtain rfl := unique_hartogs one graph_one
  have hc := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  exact (read χ hc).mpr (h χ hc)

theorem weakLaw_native_iff :
    V.{u}.SatisfiesSentence weakLaw ↔ ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → CoherentLists χ → W χ := by
  rw [weak_law_iff zf]
  unfold WeakLaw
  apply read_successors
  intro χ hc
  rw [coherentLists_iff,w_native_iff (aleph0_lt_aleph_one.le.trans hc)]

theorem weakLateLaw_native_iff :
    V.{u}.SatisfiesSentence weakLateLaw ↔ ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → LateLists χ → W χ := by
  rw [weak_late_law_iff zf]
  unfold WeakLateLaw
  apply read_successors
  intro χ hc
  rw [lateLists_iff hc,w_native_iff (aleph0_lt_aleph_one.le.trans hc)]

theorem weakWithMeeting_native_iff :
    V.{u}.SatisfiesSentence weakWithMeeting ↔
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → H ℵ₁ χ → W χ → G χ ∧ Pr (Order.succ χ) ℵ₁ := by
  rw [weak_with_meeting_iff zf]
  unfold WeakWithMeeting
  apply read_successors
  intro χ hc
  have h := aleph0_lt_aleph_one.le.trans hc
  rw [hasMeeting_iff,w_native_iff h,g_native_iff h,localPr_iff]

theorem weak_of_lists_from_derivation (hc : ℵ₁ ≤ χ) (lists : CoherentLists χ) : W χ :=
  weakLaw_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc weak_law_derives) χ hc lists

theorem weak_of_late_from_derivation (hc : ℵ₁ ≤ χ) (lists : LateLists χ) : W χ :=
  weakLateLaw_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc weak_late_law_derives) χ hc lists

theorem weak_to_pr_from_derivation (hc : ℵ₁ ≤ χ) (meet : H ℵ₁ χ) (weak : W χ) :
    G χ ∧ Pr (Order.succ χ) ℵ₁ :=
  weakWithMeeting_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc weak_with_meeting_derives) χ hc meet weak

end InfinitaryCombinatorics.DoddJensen.Guessing
