import InfinitaryCombinatorics.InnerModel.Lists.LocalFailure
import InfinitaryCombinatorics.InnerModel.Lists.Obstruction
import InfinitaryCombinatorics.InnerModel.Lists.NativeCoreWeak
import InfinitaryCombinatorics.InnerModel.NativeSizes
import InfinitaryCombinatorics.InnerModel.Guessing.NativeLocal

/-! # Local guessing failures in the full graph universe -/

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

def LocalObstructions : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₁ < κ → ¬ Pr (Order.succ κ) ℵ₁ →
    κ.IsSingular ∧ ¬ CoherentLists κ ∧ ¬ WeakSquare κ ∧
      (Presents.ordinal κ.ord).CorrectSizes ∧ SquareDrop κ (Order.succ κ).ord

def SuccessorGuessing : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₁ < κ → Pr (Order.succ κ) ℵ₁

theorem localFailure_native_iff :
    V.{u}.SatisfiesSentence localFailure ↔ LocalObstructions.{u} := by
  rw [localFailure_iff zf]
  constructor
  · intro h κ ht fail
    obtain ⟨sing,lists,weak,size,drop⟩ :=
      h _ _ _ _ graph_omega graph_one (ordinals.into (ord_lt_ord.mpr ht))
        (ordinals.cardinal κ) (hartogs κ) (fun h => fail (localPr_iff.mp h))
    rw [ord_aleph0] at size drop
    exact ⟨native_singular_iff.mp ⟨ordinals.cardinal κ,sing⟩,
      fun h => lists (coherentLists_iff.mpr h),fun h => weak (weakAt_iff.mpr h),
      (Presents.ordinal κ.ord).correctSizes_iff.mp size,dropWitness_iff.mp drop⟩
  · intro h w a t n hw one na ca next fail
    obtain rfl := hw.eq_l zf.1 graph_omega
    obtain rfl := unique_hartogs one graph_one
    obtain ⟨κ,rfl⟩ := initial ca
    obtain rfl := unique_hartogs next (hartogs κ)
    obtain ⟨sing,lists,weak,size,drop⟩ := h κ (ord_lt_ord.mp (ordinals.lt.mp na))
      (fun h => fail (localPr_iff.mpr h))
    rw [ord_aleph0]
    exact ⟨(native_singular_iff.mpr sing).2,fun h => lists (coherentLists_iff.mp h),
      fun h => weak (weakAt_iff.mp h),(Presents.ordinal κ.ord).correctSizes_iff.mpr size,
      dropWitness_iff.mpr drop⟩

theorem successorLocal_native_iff :
    V.{u}.SatisfiesSentence successorLocal ↔ SuccessorGuessing.{u} := by
  rw [successorLocal_iff zf]
  constructor
  · intro h κ ht
    exact localPr_iff.mp (h _ _ _ _ graph_omega graph_one (ordinals.into (ord_lt_ord.mpr ht))
      (ordinals.cardinal κ) (hartogs κ))
  · intro h w a t n hw one na ca next
    obtain rfl := hw.eq_l zf.1 graph_omega
    obtain rfl := unique_hartogs one graph_one
    obtain ⟨κ,rfl⟩ := initial ca
    obtain rfl := unique_hartogs next (hartogs κ)
    exact localPr_iff.mpr (h κ (ord_lt_ord.mp (ordinals.lt.mp na)))

theorem localObstructions (no : ¬ HasInnerMeasurable.{u}) : LocalObstructions.{u} :=
  localFailure_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) localFailure_derives)

theorem successorGuessing (no : ¬ HasInnerMeasurable.{u})
    (internal : CoreSingularWeakSquares.{u}) : SuccessorGuessing.{u} :=
  successorLocal_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l (nativeModels no) successorLocal_derives)
    (inK_singularWeakSquares_iff.mpr internal))

end InfinitaryCombinatorics.DoddJensen.Guessing
