import InfinitaryCombinatorics.InnerModel.Lists.ActiveFailure
import InfinitaryCombinatorics.InnerModel.Lists.NativePredicate
import InfinitaryCombinatorics.InnerModel.NativeCharts

/-! # Reading the tails of the original injection and surjection tables

The ordinal cutoff is common to both tables. For a small transitive
family of seeds it is common to all the seeds as well. The row maps
need not themselves occur in any of the corresponding inner models.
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


variable {A : V.{u}.Domain} {α μ : Ordinal.{u}} {χ : Cardinal.{u}}
variable {f g : μ.ToType → V.{u}.Domain}

private theorem read_row (f : μ.ToType → V.{u}.Domain) (i : μ.ToType)
    {P : V.{u}.Domain → Prop} :
    (∀ x, V.PairMember (pairs zf) (ordinals.point i) x (Chart.code f) → P x) ↔ P (f i) := by
  refine ⟨fun h => h _ ((entry ordinals.point f _ _).mpr ⟨i,rfl,rfl⟩),?_⟩
  intro h x hx
  obtain ⟨j,e,rfl⟩ := (entry ordinals.point f _ _).mp hx
  exact ordinals.point_inj e ▸ h

def OutsideAt (α : Ordinal.{u}) (A : V.{u}.Domain) (f g : μ.ToType → V.{u}.Domain) : Prop :=
  ∃ δ < μ, α < δ ∧ PredicateSuccessor A α δ ∧
    ∀ i : μ.ToType, δ ≤ typein (α := μ.ToType) (· < ·) i → ¬ InHierarchy A (f i) ∧ ¬ InHierarchy A (g i)

theorem outsideRows_native_iff :
    OutsideRows (ZF.modelsKP zf) (ordinals.val α) (ordinals.val μ) A
      (Chart.code f) (Chart.code g) ↔ OutsideAt α A f g := by
  constructor
  · rintro ⟨d,dm,ad,cut,h⟩
    obtain ⟨δ,lt,rfl⟩ := (ordinals.members _ _).mp dm
    refine ⟨δ,lt,ordinals.lt.mp ad,predicateHartogs_native_iff.mp cut,fun i le => ?_⟩
    have pair := h _ (ordinals.point_mem i) (ordinals.le.mpr le)
    exact ⟨fun m => (read_row f i).mp pair.1 (hierarchy_iff.mpr m),
      fun m => (read_row g i).mp pair.2 (hierarchy_iff.mpr m)⟩
  rintro ⟨δ,lt,ad,cut,h⟩
  refine ⟨_,ordinals.into lt,ordinals.into ad,predicateHartogs_native_iff.mpr cut,?_⟩
  intro b bm db
  obtain ⟨i,rfl⟩ := ordinals.points bm
  have pair := h i (ordinals.le.mp db)
  exact ⟨(read_row f i).mpr (fun m => pair.1 (hierarchy_iff.mp m)),
    (read_row g i).mpr (fun m => pair.2 (hierarchy_iff.mp m))⟩

def OutsideAll (α : Ordinal.{u}) (f g : μ.ToType → V.{u}.Domain) : Prop :=
  ∀ i < μ, ∀ s : Set (i.ToType × i.ToType), OutsideAt α (Chart.relation s) f g

theorem allOutside_native_iff :
    AllOutside (ZF.modelsKP zf) (ordinals.val α) (ordinals.val μ) (Chart.code f)
      (Chart.code g) ↔ OutsideAll α f g := by
  constructor
  · intro h i lt s
    exact outsideRows_native_iff.mp (h _ (ordinals.into lt) _ (Chart.relation_iff.mpr ⟨s,rfl⟩))
  intro h a am A rel
  obtain ⟨i,l,rfl⟩ := (ordinals.members _ _).mp am
  obtain ⟨s,rfl⟩ := Chart.relation_iff.mp rel
  exact outsideRows_native_iff.mpr (h i l s)

def OutsideSeeds (χ : Cardinal.{u}) (f g : μ.ToType → V.{u}.Domain) : Prop :=
  ∀ T, V.TransitiveSet T → ∀ X : Type u, Presents X T → #X ≤ χ →
    ∃ δ < μ, χ.ord < δ ∧ ∀ i : μ.ToType, δ ≤ typein (α := μ.ToType) (· < ·) i → ∀ s, V.mem s T →
      ∀ U, Tc_d (M := V) s U → ¬ Relative.La_d U (f i) ∧ ¬ Relative.La_d U (g i)

theorem escapesSeeds_native_iff :
    EscapesSeeds (ZF.modelsKP zf) (ordinals.val χ.ord) (ordinals.val μ) (Chart.code f)
      (Chart.code g) ↔ OutsideSeeds χ f g := by
  constructor
  · intro h T tr X e size
    obtain ⟨d,dm,ad,tail⟩ := h T tr ((e.bound_iff χ).mpr size)
    obtain ⟨δ,lt,rfl⟩ := (ordinals.members _ _).mp dm
    refine ⟨δ,lt,ordinals.lt.mp ad,fun i le s st U tc => ?_⟩
    have pair := tail _ (ordinals.point_mem i) (ordinals.le.mpr le) s st
    exact ⟨fun m => (read_row f i).mp pair.1 ⟨U,tc,m⟩,
      fun m => (read_row g i).mp pair.2 ⟨U,tc,m⟩⟩
  intro h T tr size
  obtain ⟨X,⟨e⟩⟩ := Presents.exists_index T
  obtain ⟨δ,lt,ad,tail⟩ := h T tr X e ((e.bound_iff χ).mp size)
  refine ⟨_,ordinals.into lt,ordinals.into ad,?_⟩
  intro b bm db s st
  obtain ⟨i,rfl⟩ := ordinals.points bm
  have pair := tail i (ordinals.le.mp db) s st
  exact ⟨(read_row f i).mpr (fun ⟨U,tc,m⟩ => (pair U tc).1 m),
    (read_row g i).mpr (fun ⟨U,tc,m⟩ => (pair U tc).2 m)⟩


end InfinitaryCombinatorics.DoddJensen.Guessing
