import InfinitaryCombinatorics.InnerModel.Lists.NativeOutside
import InfinitaryCombinatorics.InnerModel.Lists.NativeLocalFailure

/-! # The common iterable stage forced by failure of Pr

The conclusion quantifies over every presentation of the region.
This permits a consumer to choose the one that also witnesses the
incorrect L successor. The choice of a stage need not be canonical.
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
variable {κ : Cardinal.{u}} {μ : Ordinal.{u}}

def ActiveRegion (κ : Cardinal.{u}) (μ : Ordinal.{u}) : Prop :=
  AllBoundedLimits μ ∧ SquareDrop κ μ ∧
    ∀ H f g, Chart.Tables κ μ H f g →
      (∃ Y U, InCore Y ∧ InCore U ∧ Dj_iterable_d (ZF.modelsKP zf) (ordinals.val μ) Y U ∧
        V.MemberSubset H Y) ∧ OutsideAll κ.ord f g ∧ OutsideSeeds κ f g

theorem activeAt_native_iff :
    ActiveAt (ZF.modelsKP zf) (ordinals.val Ordinal.omega0) (ordinals.val κ.ord)
      (ordinals.val μ) ↔ ActiveRegion κ μ := by
  constructor
  · rintro ⟨lim,drop,h⟩
    refine ⟨boundedLimits_native_iff.mp lim,dropWitness_iff.mp drop,fun H f g tables => ?_⟩
    obtain ⟨stage,all,tail⟩ := h H _ _ (localCharts_native_iff.mpr ⟨f,g,rfl,rfl,tables⟩)
    exact ⟨stage,allOutside_native_iff.mp all,escapesSeeds_native_iff.mp tail⟩
  rintro ⟨lim,drop,h⟩
  refine ⟨boundedLimits_native_iff.mpr lim,dropWitness_iff.mpr drop,fun H F G charts => ?_⟩
  obtain ⟨f,g,rfl,rfl,tables⟩ := localCharts_native_iff.mp charts
  obtain ⟨stage,all,tail⟩ := h _ _ _ tables
  exact ⟨stage,allOutside_native_iff.mpr all,escapesSeeds_native_iff.mpr tail⟩

def ActiveObstructions : Prop :=
  ∀ κ : Cardinal.{u}, ℵ₁ < κ → ¬ Pr (Order.succ κ) ℵ₁ →
    κ.IsSingular ∧ ActiveRegion κ (Order.succ κ).ord

theorem activeFailure_native_iff :
    V.{u}.SatisfiesSentence activeFailure ↔ ActiveObstructions.{u} := by
  rw [activeFailure_iff zf]
  constructor
  · intro h κ ht fail
    obtain ⟨sing,active⟩ := h _ _ _ _ graph_omega graph_one (ordinals.into (ord_lt_ord.mpr ht))
      (ordinals.cardinal κ) (hartogs κ) (fun pr => fail (localPr_iff.mp pr))
    rw [ord_aleph0] at active
    exact ⟨native_singular_iff.mp ⟨ordinals.cardinal κ,sing⟩,activeAt_native_iff.mp active⟩
  intro h w a t n hw one na ca next fail
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain rfl := unique_hartogs one graph_one
  obtain ⟨κ,rfl⟩ := initial ca
  obtain rfl := unique_hartogs next (hartogs κ)
  obtain ⟨sing,active⟩ := h κ (ord_lt_ord.mp (ordinals.lt.mp na))
    (fun pr => fail (localPr_iff.mpr pr))
  rw [ord_aleph0]
  exact ⟨(native_singular_iff.mpr sing).2,activeAt_native_iff.mpr active⟩

theorem ActiveRegion.joint (h : ActiveRegion κ μ) :
    ∃ H f g Y U, Chart.Tables κ μ H f g ∧ Chart.Collapse κ f g ∧
      InCore Y ∧ InCore U ∧ Dj_iterable_d (ZF.modelsKP zf) (ordinals.val μ) Y U ∧
      V.MemberSubset H Y ∧ OutsideAll κ.ord f g ∧ OutsideSeeds κ f g := by
  obtain ⟨H,f,g,tables,_,collapse,_⟩ := h.2.1
  obtain ⟨⟨Y,U,cy,cu,iter,sub⟩,all,tail⟩ := h.2.2 H f g tables
  exact ⟨H,f,g,Y,U,tables,collapse,cy,cu,iter,sub,all,tail⟩


end InfinitaryCombinatorics.DoddJensen.Guessing
