import InfinitaryCombinatorics.InnerModel.SizeComparison
import InfinitaryCombinatorics.InnerModel.Presentations
import InfinitaryCombinatorics.InnerModel.NativeCoreSquare

/-! # Size correctness for an arbitrary presented set of K

The test uses external cardinalities of small index sets and requires
the actual injection graphs to be in the core. The ambient use of
choice to present a set never makes its presentation a member of K.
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

namespace Presents
variable {X : Type u} {A : V.{u}.Domain} (a : Presents X A)

def CorrectSizes : Prop :=
  ∀ {Y : Type u} {B : V.{u}.Domain} (b : Presents Y B), InCore B →
    (#Y ≤ #X ↔ b.EmbedsInCore a)

def CorrectHartogs : Prop :=
  ∀ β : Ordinal.{u}, β < (Order.succ (#X)).ord ↔ (ordinal β).EmbedsInCore a

include a in
theorem presentedHartogs :
    V.IsHartogsNumber (pairs zf) (ordinals.val (Order.succ (#X)).ord) A := by
  refine ⟨ordinals.ordinal _,?_⟩
  intro x ox
  obtain ⟨β,rfl⟩ := all_ordinals ox
  exact ((hartogs (#X)).2 _ ox).trans (((ordinal β).bound_iff (#X)).trans
    ((ordinal β).le_iff a).symm)

theorem correctSizes_iff :
    CoreSizeAgreement (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) A ↔ a.CorrectSizes := by
  constructor
  · intro h Y B b hb
    exact (b.le_iff a).symm.trans ((h B hb).trans (b.coreSmall_iff a))
  · intro h B hb
    obtain ⟨Y,⟨b⟩⟩ := exists_index B
    exact (b.le_iff a).trans ((h b hb).trans (b.coreSmall_iff a).symm)

theorem correctHartogs_iff :
    CoreHartogs (ZF.modelsKP zf) (ordinals.val Ordinal.omega0)
      (ordinals.val (Order.succ (#X)).ord) A ↔ a.CorrectHartogs := by
  constructor
  · intro h β
    exact ordinals.lt.symm.trans ((h.2 _ (ordinals.ordinal β)).trans ((ordinal β).coreSmall_iff a))
  · intro h
    refine ⟨ordinals.ordinal _,fun b ob => ?_⟩
    obtain ⟨β,rfl⟩ := all_ordinals ob
    exact ordinals.lt.trans ((h β).trans ((ordinal β).coreSmall_iff a).symm)

end Presents

def SizeCorrectness : Prop :=
  ∀ {X : Type u} {A : V.{u}.Domain} (a : Presents X A), InCore A →
    (a.CorrectHartogs ↔ a.CorrectSizes)

def SingularSizeCorrectness : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → (Presents.ordinal κ.ord).CorrectSizes

theorem sizeCriterion_native_iff :
    V.{u}.SatisfiesSentence sizeCriterion ↔ SizeCorrectness.{u} := by
  rw [sizeCriterion_iff zf]
  constructor
  · intro h X A a ha
    exact a.correctHartogs_iff.symm.trans
      ((h _ _ _ ordinals.omega ha a.presentedHartogs).trans a.correctSizes_iff)
  · intro h w A t hw ha ht
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨X,⟨a⟩⟩ := Presents.exists_index A
    rw [unique_hartogs ht a.presentedHartogs]
    exact a.correctHartogs_iff.trans ((h a ha).trans a.correctSizes_iff.symm)

theorem singularSizes_native_iff :
    V.{u}.SatisfiesSentence singularSizes ↔ SingularSizeCorrectness.{u} := by
  rw [singularSizes_iff zf]
  constructor
  · intro h κ sing
    exact (Presents.ordinal κ.ord).correctSizes_iff.mp (h _ _ ordinals.omega
      (native_singular_iff.mpr sing))
  · intro h w a hw sing
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ,rfl⟩ := initial sing.1
    exact (Presents.ordinal κ.ord).correctSizes_iff.mpr (h κ (native_singular_iff.mp sing))

theorem sizeCorrectness : SizeCorrectness.{u} :=
  sizeCriterion_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc sizeCriterion_derives)

theorem singularSizeCorrectness (no : ¬ HasInnerMeasurable.{u}) : SingularSizeCorrectness.{u} :=
  singularSizes_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) singularSizes_derives)

variable {κ : Cardinal.{u}}

theorem core_injection_of_small (no : ¬ HasInnerMeasurable.{u}) (sing : κ.IsSingular)
    {Y : Type u} {B : V.{u}.Domain} (b : Presents Y B) (hb : InCore B) (le : #Y ≤ κ) :
    ∃ j : Y ↪ κ.ord.ToType, InCore (b.mapCode (Presents.ordinal κ.ord) j) :=
  ((singularSizeCorrectness no κ sing b hb).mp (by rwa [mk_ord_toType])).2

end InfinitaryCombinatorics.DoddJensen
