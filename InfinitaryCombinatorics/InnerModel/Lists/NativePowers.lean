import InfinitaryCombinatorics.InnerModel.Lists.PredicatePower
import InfinitaryCombinatorics.InnerModel.Lists.NativePredicate

/-! # Relative power sets and injections on their actual members

Use the small family of subsets with codes in J[A]. Testing its size
in the external universe would forget whether the witnessing maps
belong to J[A]. Both directions below retain the graphs of the maps.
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


variable {A P S T : V.{u}.Domain} {α μ : Ordinal.{u}}

def relativePowers (A : V.{u}.Domain) (α : Ordinal.{u}) : Set (Set α.ToType) :=
  {B | InHierarchy A (subset B)}

theorem mem_relativePowers {x : V.{u}.Domain} :
    V.mem x (family (relativePowers A α)) ↔ InHierarchy A x ∧
      V.MemberSubset x (ordinals.val α) := by
  rw [mem_family]
  constructor
  · rintro ⟨B,m,rfl⟩
    exact ⟨m,inOrdinal B⟩
  rintro ⟨m,small⟩
  have e := subset_row small
  refine ⟨_,?_,e.symm⟩
  change InHierarchy A (subset (ordinals.row α x))
  exact e.symm ▸ m

theorem predicatePower_native_iff :
    PredicatePower (M := V) A (ordinals.val α) P ↔
      P = family (relativePowers A α) ∧ InHierarchy A P := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨?_,hierarchy_iff.mp m⟩
    apply zf.1.eq_of_same_members
    intro x
    exact (h x).trans ((and_congr hierarchy_iff Iff.rfl).trans mem_relativePowers.symm)
  rintro ⟨rfl,m⟩
  refine ⟨hierarchy_iff.mpr m,fun x => ?_⟩
  exact mem_relativePowers.trans (and_congr hierarchy_iff.symm Iff.rfl)

def EmbedsInHierarchy {X Y : Type u} (A : V.{u}.Domain) (s : Presents X S)
    (t : Presents Y T) : Prop := ∃ f : X ↪ Y, InHierarchy A (s.mapCode t f)

theorem indexed_presentation_iff {X Y : Type u} (s : Presents X S) (t : Presents Y T) :
    ClassIndexed (ZF.modelsKP zf) A T S ↔ EmbedsInHierarchy A s t := by
  constructor
  · rintro ⟨F,m,h⟩
    obtain ⟨f,rfl⟩ := (s.injection_iff t).mp h
    exact ⟨f,hierarchy_iff.mp m⟩
  rintro ⟨f,m⟩
  exact ⟨_,hierarchy_iff.mpr m,(s.injection_iff t).mpr ⟨f,rfl⟩⟩

def RelativeStrongLimit (A : V.{u}.Domain) (μ : Ordinal.{u}) : Prop :=
  ∀ α < μ, InHierarchy A (family (relativePowers A α)) ∧
    EmbedsInHierarchy A (familyPresentation (relativePowers A α)) (Presents.ordinal μ) ∧
    ¬ EmbedsInHierarchy A (Presents.ordinal μ) (familyPresentation (relativePowers A α))

theorem predicateStrong_native_iff :
    PredicateStrong (ZF.modelsKP zf) A (ordinals.val μ) ↔ RelativeStrongLimit A μ := by
  constructor
  · intro h α lt
    obtain ⟨P,p,le,gt⟩ := h _ (ordinals.into lt)
    obtain ⟨rfl,m⟩ := predicatePower_native_iff.mp p
    exact ⟨m,(indexed_presentation_iff _ _).mp le,
      fun bad => gt ((indexed_presentation_iff _ _).mpr bad)⟩
  intro h a am
  obtain ⟨α,lt,rfl⟩ := (ordinals.members _ _).mp am
  obtain ⟨m,le,gt⟩ := h α lt
  exact ⟨_,predicatePower_native_iff.mpr ⟨rfl,m⟩,(indexed_presentation_iff _ _).mpr le,
    fun bad => gt ((indexed_presentation_iff _ _).mp bad)⟩

def AllBoundedStrong (μ : Ordinal.{u}) : Prop :=
  ∀ i < μ, ∀ R : Set (i.ToType × i.ToType), RelativeStrongLimit (Chart.relation R) μ

theorem boundedStrong_native_iff :
    BoundedStrong (ZF.modelsKP zf) (ordinals.val μ) ↔ AllBoundedStrong μ := by
  constructor
  · intro h i lt R
    exact predicateStrong_native_iff.mp (h _ (ordinals.into lt) _
      (Chart.relation_iff.mpr ⟨R,rfl⟩))
  intro h a am R rel
  obtain ⟨i,l,rfl⟩ := (ordinals.members _ _).mp am
  obtain ⟨s,rfl⟩ := Chart.relation_iff.mp rel
  exact predicateStrong_native_iff.mpr (h i l s)


end InfinitaryCombinatorics.DoddJensen.Guessing
