import InfinitaryCombinatorics.InnerModel.Lists.NativePowers
import InfinitaryCombinatorics.InnerModel.Lists.InaccessibleFailure
import InfinitaryCombinatorics.InnerModel.Presentations

/-! # Simultaneous rank sections of relative hierarchies

The witnesses are sets of the graph universe. Retain the full internal
certificate and also read it as satisfaction of ZFC in the actual
membership structure on the section. The predicate may depend on T.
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

open ShelahGuessing YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
variable {A D B T : V.{u}.Domain} {μ : Ordinal.{u}} {χ : Cardinal.{u}}

def RankSection (μ : Ordinal.{u}) (A D B : V.{u}.Domain) : Prop :=
  InHierarchy A B ∧ (∀ x, V.mem x B ↔ InHierarchy A x ∧ V.mem x D) ∧
    V.TransitiveSet B ∧ (∀ β : Ordinal.{u}, V.mem (ordinals.val β) B ↔ β < μ) ∧
    ∃ c R, Smem_d (pairs zf) c B R ∧ Zc_model_d (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) c B R

theorem certifiedRank_native_iff :
    CertifiedRank (ZF.modelsKP zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val μ) A D B ↔
      RankSection μ A D B := by
  constructor
  · rintro ⟨m,h,tr,ht,c⟩
    exact ⟨hierarchy_iff.mp m,fun x => (h x).trans (and_congr hierarchy_iff Iff.rfl),
      tr,fun β => (ht _ (ordinals.ordinal β)).trans ordinals.lt,c⟩
  rintro ⟨m,h,tr,ht,c⟩
  refine ⟨hierarchy_iff.mpr m,fun x => (h x).trans (and_congr hierarchy_iff.symm Iff.rfl),
    tr,?_,c⟩
  intro x ox
  obtain ⟨β,rfl⟩ := all_ordinals ox
  exact (ht β).trans ordinals.lt.symm

theorem RankSection.models (h : RankSection μ A D B) (m : V.mem T B) :
    (rt_model_l B (show Nonempty {x // V.mem x B} from ⟨⟨T,m⟩⟩)).Models ZFC :=
  (certifiedRank_native_iff.mpr h).models zf graph_omega ⟨⟨T,m⟩⟩

def SmallCapture (χ : Cardinal.{u}) (μ : Ordinal.{u}) : Prop :=
  ∀ D, V_d (pairs zf) (ordinals.val μ) D →
    ∀ T, V.TransitiveSet T → ∀ X : Type u, Presents X T → #X ≤ χ →
      ∃ i < μ, ∃ (s : Set (i.ToType × i.ToType)) (B : V.{u}.Domain),
        V.mem T B ∧ RankSection μ (Chart.relation s) D B

theorem capturesSmall_native_iff :
    CapturesSmall (ZF.modelsKP zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val μ) ↔ SmallCapture χ μ := by
  constructor
  · intro h D rank T tr X e size
    obtain ⟨a,am,R,B,rel,tb,cert⟩ := h D rank T tr ((e.bound_iff χ).mpr size)
    obtain ⟨i,l,rfl⟩ := (ordinals.members _ _).mp am
    obtain ⟨s,rfl⟩ := Chart.relation_iff.mp rel
    exact ⟨i,l,s,B,tb,certifiedRank_native_iff.mp cert⟩
  intro h D rank T tr size
  obtain ⟨X,⟨e⟩⟩ := Presents.exists_index T
  obtain ⟨i,l,s,B,tb,cert⟩ := h D rank T tr X e ((e.bound_iff χ).mp size)
  exact ⟨_,ordinals.into l,_,B,Chart.relation_iff.mpr ⟨s,rfl⟩,tb,certifiedRank_native_iff.mpr cert⟩

def InaccessibleObstruction (χ : Cardinal.{u}) : Prop :=
  AllBoundedLimits (Order.succ χ).ord ∧ AllBoundedStrong (Order.succ χ).ord ∧
    SmallCapture χ (Order.succ χ).ord

theorem inaccessibleAt_native_iff (hc : ℵ₁ ≤ χ) :
    InaccessibleAt (ZF.modelsKP zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val χ.ord)
      (ordinals.val (Order.succ χ).ord) ↔ InaccessibleObstruction χ := by
  have w := aleph_one_le_iff.mp hc
  have wm := ordinals.into (ord_lt_ord.mpr (w.trans (Order.lt_succ χ)))
  have reg := ordinals.regular (isRegular_succ w.le)
  unfold InaccessibleAt InaccessibleObstruction
  exact ⟨fun h => ⟨boundedLimits_native_iff.mp h.2.2.1,
    boundedStrong_native_iff.mp h.2.2.2.1,capturesSmall_native_iff.mp h.2.2.2.2⟩,
    fun h => ⟨wm,reg,boundedLimits_native_iff.mpr h.1,
      boundedStrong_native_iff.mpr h.2.1,capturesSmall_native_iff.mpr h.2.2⟩⟩

def Obstructions : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → (¬ W χ ∨ (H ℵ₁ χ ∧ ¬ Pr (Order.succ χ) ℵ₁)) →
    InaccessibleObstruction χ

theorem inaccessibleFailure_native_iff :
    V.{u}.SatisfiesSentence inaccessibleFailure ↔ Obstructions.{u} := by
  rw [inaccessibleFailure_iff zf]
  constructor
  · intro h κ ht fail
    apply (inaccessibleAt_native_iff ht).mp
    apply h _ _ _ (ordinals.val (ℵ₁ : Cardinal.{u}).ord)
    refine ⟨graph_omega,ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp ht)),
      ordinals.cardinal κ,hartogs κ,graph_one,?_⟩
    rwa [w_native_iff (aleph0_lt_aleph_one.le.trans ht),hasMeeting_iff,localPr_iff]
  rintro h w c m n ⟨hw,wc,cc,next,one,bad⟩
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨κ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs κ)
  obtain rfl := unique_hartogs one graph_one
  have ht := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  rw [w_native_iff (aleph0_lt_aleph_one.le.trans ht),hasMeeting_iff,localPr_iff] at bad
  exact (inaccessibleAt_native_iff ht).mpr (h κ ht bad)


end InfinitaryCombinatorics.DoddJensen.Guessing
