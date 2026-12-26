import InfinitaryCombinatorics.InnerModel.Guessing.NativeLadders
import InfinitaryCombinatorics.InnerModel.Guessing.NativeGCH
import InfinitaryCombinatorics.InnerModel.Guessing.NativeWeak

/-! # Closed ladder theorems, read back as cardinal statements

The first comparison retains two separate arithmetic hypotheses and
any regular uncountable ambient cardinal. The last theorem specializes
the ZFC + GCH derivation to a singular predecessor of cofinality ω.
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

theorem guessEquivalence_native_iff :
    V.{u}.SatisfiesSentence guessEquivalence ↔
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → H ℵ₁ χ → (G χ ↔ Pr (Order.succ χ) ℵ₁) := by
  rw [guess_equivalence_iff zf]
  unfold GuessEquivalence
  apply read_successors
  intro χ hc
  rw [hasMeeting_iff,g_native_iff (aleph0_lt_aleph_one.le.trans hc),localPr_iff]

theorem ladderEquivalence_native_iff :
    V.{u}.SatisfiesSentence ladderEquivalence ↔
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → (¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ) := by
  rw [ladder_equivalence_iff zf]
  unfold LadderEquivalence
  apply read_successors
  intro χ hc
  rw [localPr_iff,ladders_native_iff (aleph0_lt_aleph_one.le.trans hc)]

def ArithmeticDirections : Prop :=
  ∀ μ : Cardinal.{u}, ℵ₀ < μ → μ.IsRegular →
    (2 ^ (ℵ₀ : Cardinal.{u}) < μ → LaddersAt μ → ¬ GuessAt μ) ∧
    (μ ^ (ℵ₀ : Cardinal.{u}) = μ ∧ (ℵ₁ : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < μ →
      ¬ GuessAt μ → LaddersAt μ)

theorem ladderDirections_native_iff :
    V.{u}.SatisfiesSentence ladderDirections ↔ ArithmeticDirections.{u} := by
  rw [ladder_directions_iff zf]
  constructor
  · intro h μ hu reg
    let : NoMaxOrder (Point μ) := Cardinal.noMaxOrder hu.le
    have dir := h _ _ _ graph_omega (ordinals.into (ord_lt_ord.mpr hu))
      (ordinals.regular reg) graph_one
    rw [smallContinuum_iff,countablePowers_iff,objectG_iff,objectLadders_iff] at dir
    exact dir
  intro h w m n hw wm reg one
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨μ,rfl⟩ := initial reg.isCardinal
  obtain rfl := unique_hartogs one graph_one
  have hu := ord_lt_ord.mp (ordinals.lt.mp wm)
  have mr : μ.IsRegular := ⟨hu.le,(ord_injective (ordinals.injective (cofinality_read reg))).le⟩
  let : NoMaxOrder (Point μ) := Cardinal.noMaxOrder hu.le
  rw [smallContinuum_iff,countablePowers_iff,objectG_iff,objectLadders_iff]
  exact h μ hu mr

theorem guess_equivalence_from_derivation (hc : ℵ₁ ≤ χ) (meet : H ℵ₁ χ) :
    G χ ↔ Pr (Order.succ χ) ℵ₁ :=
  guessEquivalence_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc guess_equivalence_derives) χ hc meet

theorem ladder_directions_from_derivation : ArithmeticDirections.{u} :=
  ladderDirections_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc ladder_directions_derives)

theorem ladder_equivalence_from_derivation
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ) (hc : ℵ₁ ≤ χ) :
    ¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ :=
  ladderEquivalence_native_iff.mp
    (FirstOrderSemantics.sound_l (zfc_gch_native_iff.mpr gch) ladder_equivalence_derives) χ hc

theorem not_pr_iff_ladders_from_derivation
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)
    (hs : χ.IsSingular) (cf : χ.ord.cof = ℵ₀) :
    ¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ :=
  ladder_equivalence_from_derivation gch (aleph_one_le_iff.mpr (cf.symm.trans_lt hs.cof_ord_lt))

end InfinitaryCombinatorics.DoddJensen.Guessing
