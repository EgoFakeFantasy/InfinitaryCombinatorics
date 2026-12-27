import Formalizations.CHBracket.GraphFilter

/-!
# Internal sequences and arbitrary small intersections

A map into the family of measure-one sets has a graph in the model.
Every internal such graph is read back as a native map. Completeness
uses all index types of smaller cardinality, including the empty one.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
namespace Measures
open Cubical Filter
open YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.FilterZF
variable {κ : Cardinal.{0}}

variable {Y : Type} {μ : V.{0}.Domain}

theorem all_iff {P : Set (Set (Stage κ))} (a : Presents Y μ) (f : Y → P)
    (i : Stage κ) :
    Ed_all_d μ (family P) (a.mapCode (familyPresentation P) f) (ordinals.point i) ↔
      ∀ y, i ∈ (f y).val := by
  let b := familyPresentation P
  constructor
  · exact fun h y => (point_iff _ _).mp
      (h _ (a.point y) _ (b.point (f y)) (a.mapEntry b f y))
  intro g x hx s _ e
  obtain ⟨y,rfl⟩ := (a.mem _).mp hx
  have eq : s = b.code (f y) := a.value b (f := f) (i := y) e
  subst s
  exact (point_iff _ _).mpr (g y)

theorem complete (m : MeasureAt κ) : Ed_complete_d (base κ) (base κ) (code m.ultra) := by
  intro α hα F fn
  obtain ⟨β,l,rfl⟩ := (ordinals.members _ _).mp hα
  let a := Presents.ordinal β
  let P := m.U.sets
  obtain ⟨f,rfl⟩ := a.mapCode_read (familyPresentation P)
    (InnerModel.fn0_function_l (ZF.modelsKP zf) fn)
  let s := {i : Stage κ | ∀ y, i ∈ (f y).val}
  have big : s ∈ m.U := m.meet ((mk_toType β).trans_lt (lt_ord.mp l))
    (P := fun y i => i ∈ (f y).val) (fun y => (f y).property)
  refine ⟨subset s,(code_iff P _).mpr big,fun x => ⟨fun h => ⟨inOrdinal s _ h,?_⟩,?_⟩⟩
  · obtain ⟨i,hi,rfl⟩ := (mem_subset _ _).mp h
    exact (all_iff a f i).mpr hi
  rintro ⟨h,t⟩
  obtain ⟨i,rfl⟩ := ordinals.points h
  exact (point_iff s i).mpr ((all_iff a f i).mp t)

theorem present (X : Type) : Nonempty (Presents X (base (#X))) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_ord_toType #X)
  let a := index (#X)
  refine ⟨⟨fun i => a.code (e.symm i),a.inj.comp e.symm.injective,?_⟩⟩
  intro z
  exact (a.mem z).trans ⟨fun ⟨i,h⟩ => ⟨e i,by simpa using h⟩,
    fun ⟨i,h⟩ => ⟨e.symm i,h⟩⟩

theorem meet {u : Ultrafilter (Stage κ)} (h : Ed_complete_d (base κ) (base κ) (code u))
    (small : #Y < κ) {Q : Y → Stage κ → Prop}
    (all : ∀ y, ∀ᶠ i in u.toFilter, Q y i) : ∀ᶠ i in u.toFilter, ∀ y, Q y i := by
  let P := u.toFilter.sets
  let f : Y → P := fun y => ⟨{i | Q y i},all y⟩
  obtain ⟨a⟩ := present Y
  have l := ordinals.into (ord_lt_ord.mpr small)
  obtain ⟨r,big,spec⟩ := h _ l _
    (InnerModel.fn0_of_function_l (ZF.modelsKP zf) (a.mapFunction (familyPresentation P) f))
  obtain ⟨s,hs,rfl⟩ := (mem_family P _).mp big
  exact u.toFilter.sets_of_superset hs fun i hi =>
    (all_iff a f i).mp (((spec _).mp ((point_iff s i).mpr hi)).2)

end Measures

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
