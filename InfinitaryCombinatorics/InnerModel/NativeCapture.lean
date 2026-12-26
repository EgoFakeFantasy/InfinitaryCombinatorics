import InfinitaryCombinatorics.InnerModel.ComparisonCapture
import InfinitaryCombinatorics.InnerModel.NativeCharts

/-! # Comparison above arbitrary bounds in the graph universe

The parameters form an arbitrary small family of sets. The stage is
chosen once for the entire family. Its critical point is a genuine
uncountable regular cardinal of the ambient universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u


def StageAbove {I : Type u} (x : I → V.{u}.Domain) (δ : Ordinal.{u}) : Prop :=
  ∃ (κ : Cardinal.{u}) (t : V.{u}.Domain), δ < κ.ord ∧ ℵ₀ < κ ∧ κ.IsRegular ∧
    ComparisonCode (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val κ.ord) t ∧
    InCore t ∧ ¬ L_d t ∧ (∀ y, Dj_mouse_construct_d t y → InCore y) ∧
    ∀ i, InCore (x i) ↔ Dj_mouse_construct_d t (x i)

def CofinalCapture : Prop :=
  ∀ {I : Type u} (x : I → V.{u}.Domain) (δ : Ordinal.{u}), StageAbove x δ

theorem capture_iff {I : Type u} {X : V.{u}.Domain} {x : I → V.{u}.Domain}
    (mem : ∀ z, V.mem z X ↔ ∃ i, z = x i) (δ : Ordinal.{u}) :
    Captures (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) X (ordinals.val δ) ↔
      StageAbove x δ := by
  constructor
  · rintro ⟨a, t, da, code, ct, nt, sub, same⟩
    obtain ⟨F, b, Y, U, stage, str⟩ := code
    obtain ⟨κ, rfl⟩ := initial stage.2.1.isCardinal
    have big := omega0_lt_ord.mp (ordinals.lt.mp stage.1)
    have reg : κ.IsRegular :=
      ⟨big.le, (ord_injective (ordinals.injective (cofinality_read stage.2.1))).le⟩
    exact ⟨κ, t, ordinals.lt.mp da, big, reg, ⟨F, b, Y, U, stage, str⟩, ct, nt, sub,
      fun i => same _ ((mem _).mpr ⟨i, rfl⟩)⟩
  · rintro ⟨κ, t, dk, _, _, code, ct, nt, sub, same⟩
    refine ⟨_, t, ordinals.into dk, code, ct, nt, sub, fun z zx => ?_⟩
    obtain ⟨i, rfl⟩ := (mem _).mp zx
    exact same i

theorem cofinalCapture_iff :
    (∀ X d, V.{u}.IsOrdinal d →
      Captures (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) X d) ↔ CofinalCapture.{u} := by
  constructor
  · intro h I x δ
    exact (capture_iff (mem_collect x) δ).mp (h _ _ (ordinals.ordinal _))
  · intro h X d od
    obtain ⟨δ, rfl⟩ := all_ordinals od
    obtain ⟨I, ⟨e⟩⟩ := Presents.exists_index X
    exact (capture_iff e.mem δ).mpr (h e.code δ)

theorem comparisonCapture_native_iff :
    V.{u}.SatisfiesSentence comparisonCapture ↔
      ((∃ x : V.{u}.Domain, InCore x ∧ ¬ L_d x) ↔ CofinalCapture.{u}) := by
  rw [comparisonCapture_iff zf]
  constructor
  · intro h
    exact (h _ ordinals.omega).trans cofinalCapture_iff
  · intro h w hw
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    exact h.trans cofinalCapture_iff.symm

theorem cofinalCapture :
    (∃ x : V.{u}.Domain, InCore x ∧ ¬ L_d x) ↔ CofinalCapture.{u} :=
  comparisonCapture_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc comparisonCapture_derives)

end InfinitaryCombinatorics.DoddJensen
