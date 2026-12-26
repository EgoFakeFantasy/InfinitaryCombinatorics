import InfinitaryCombinatorics.InnerModel.Lists.WeakDichotomy
import InfinitaryCombinatorics.InnerModel.Guessing.NativeWeak
import InfinitaryCombinatorics.InnerModel.NativeChartRows

/-! # All small relation predicates in the graph universe

The same actual injection graphs witness the native cardinal bounds.
The ordinal source and target can both be collapsed outside the
predicate universe. External cardinal identity is never used to
compute a successor there.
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
variable {A Y : V.{u}.Domain} {α β δ μ : Ordinal.{u}}

/-- The graph occurs somewhere in the full relative hierarchy. -/
def InHierarchy (A x : V.{u}.Domain) : Prop :=
  ∃ (θ : Ordinal.{u}) (X : V.{u}.Domain),
    Ja_value_d (M := V) A (ordinals.val θ) X ∧ V.mem x X

theorem hierarchy_iff {x : V.{u}.Domain} :
    Ja_member_d (M := V) A x ↔ InHierarchy A x := by
  constructor
  · rintro ⟨a,X,oa,lev,h⟩
    obtain ⟨θ,rfl⟩ := all_ordinals oa
    exact ⟨θ,X,lev,h⟩
  exact fun ⟨θ,X,lev,h⟩ => ⟨_,X,ordinals.ordinal θ,lev,h⟩

def PredicateSuccessor (A : V.{u}.Domain) (α δ : Ordinal.{u}) : Prop :=
  ∀ β : Ordinal.{u}, β < δ ↔ ∃ f : β.ToType ↪ α.ToType, InHierarchy A (injection f)

def PredicateLimitAt (A : V.{u}.Domain) (μ : Ordinal.{u}) : Prop :=
  ∀ α < μ, ∃ δ < μ, PredicateSuccessor A α δ

def AllBoundedLimits (μ : Ordinal.{u}) : Prop :=
  ∀ i < μ, ∀ R : Set (i.ToType × i.ToType), PredicateLimitAt (Chart.relation R) μ

theorem indexedAt_native_iff :
    IndexedAt (pairs zf) (ordinals.val α) Y (ordinals.val β) ↔
      ∃ f : β.ToType ↪ α.ToType, V.mem (injection f) Y := by
  constructor
  · rintro ⟨F,m,inj⟩
    obtain ⟨f,rfl⟩ := ((Presents.ordinal β).injection_iff (Presents.ordinal α)).mp inj
    exact ⟨f,m⟩
  rintro ⟨f,m⟩
  exact ⟨_,m,((Presents.ordinal β).injection_iff (Presents.ordinal α)).mpr ⟨f,rfl⟩⟩

theorem classIndexed_native_iff :
    ClassIndexed (ZF.modelsKP zf) A (ordinals.val α) (ordinals.val β) ↔
      ∃ f : β.ToType ↪ α.ToType, InHierarchy A (injection f) := by
  constructor
  · rintro ⟨F,m,inj⟩
    obtain ⟨f,rfl⟩ := ((Presents.ordinal β).injection_iff (Presents.ordinal α)).mp inj
    exact ⟨f,hierarchy_iff.mp m⟩
  rintro ⟨f,m⟩
  exact ⟨_,hierarchy_iff.mpr m,
    ((Presents.ordinal β).injection_iff (Presents.ordinal α)).mpr ⟨f,rfl⟩⟩

theorem predicateHartogs_native_iff :
    PredicateHartogs (ZF.modelsKP zf) A (ordinals.val α) (ordinals.val δ) ↔
      PredicateSuccessor A α δ := by
  constructor
  · intro h β
    exact ordinals.lt.symm.trans ((h.2 _ (ordinals.ordinal β)).trans classIndexed_native_iff)
  intro h
  refine ⟨ordinals.ordinal _,fun b ob => ?_⟩
  obtain ⟨β,rfl⟩ := all_ordinals ob
  exact ordinals.lt.trans ((h β).trans classIndexed_native_iff.symm)

theorem predicateLimit_native_iff :
    PredicateLimit (ZF.modelsKP zf) A (ordinals.val μ) ↔ PredicateLimitAt A μ := by
  constructor
  · intro h α lt
    obtain ⟨d,dm,cut⟩ := h _ (ordinals.into lt)
    obtain ⟨δ,l,rfl⟩ := (ordinals.members _ _).mp dm
    exact ⟨δ,l,predicateHartogs_native_iff.mp cut⟩
  intro h a am
  obtain ⟨α,l,rfl⟩ := (ordinals.members _ _).mp am
  obtain ⟨δ,lt,cut⟩ := h _ l
  exact ⟨_,ordinals.into lt,predicateHartogs_native_iff.mpr cut⟩

theorem boundedLimits_native_iff :
    BoundedLimits (ZF.modelsKP zf) (ordinals.val μ) ↔ AllBoundedLimits μ := by
  constructor
  · intro h i lt R
    exact predicateLimit_native_iff.mp (h _ (ordinals.into lt) _
      (Chart.relation_iff.mpr ⟨R,rfl⟩))
  intro h a am R rel
  obtain ⟨i,l,rfl⟩ := (ordinals.members _ _).mp am
  obtain ⟨s,rfl⟩ := Chart.relation_iff.mp rel
  exact predicateLimit_native_iff.mpr (h i l s)

theorem numberCut_native_iff :
    NumberCut (pairs zf) (ordinals.val α) (ordinals.val μ) Y (ordinals.val δ) ↔
      α < δ ∧ δ < μ ∧ ∀ β < μ, (∃ f : β.ToType ↪ α.ToType, V.mem (injection f) Y) ↔
        β < δ := by
  refine and_congr ordinals.lt (and_congr ordinals.lt ?_)
  constructor
  · intro h β lt
    exact indexedAt_native_iff.symm.trans ((h _ (ordinals.into lt)).trans ordinals.lt)
  intro h b bm
  obtain ⟨β,lt,rfl⟩ := (ordinals.members _ _).mp bm
  exact indexedAt_native_iff.trans ((h β lt).trans ordinals.lt.symm)

theorem weakDichotomy_native_iff :
    V.{u}.SatisfiesSentence weakDichotomy ↔
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → W χ ∨ AllBoundedLimits (Order.succ χ).ord := by
  rw [weakDichotomy_iff zf]
  unfold WeakDichotomyLaw
  apply read_successors
  intro χ hc
  rw [w_native_iff (aleph0_lt_aleph_one.le.trans hc),boundedLimits_native_iff]

theorem meetingDichotomy_native_iff :
    V.{u}.SatisfiesSentence meetingDichotomy ↔ ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → H ℵ₁ χ →
      Pr (Order.succ χ) ℵ₁ ∨ AllBoundedLimits (Order.succ χ).ord := by
  rw [meetingDichotomy_iff zf]
  unfold MeetingDichotomyLaw
  apply read_successors
  intro χ _
  rw [hasMeeting_iff,localPr_iff,boundedLimits_native_iff]

end InfinitaryCombinatorics.DoddJensen.Guessing
