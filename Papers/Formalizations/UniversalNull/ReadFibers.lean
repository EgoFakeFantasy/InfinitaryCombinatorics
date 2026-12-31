import Formalizations.UniversalNull.FamilyLanguage
import Formalizations.UniversalNull.IndexedRelations
import Formalizations.UniversalNull.NullValues

/-! Internal sections and their full union. Using equality in
the quotient avoids any choice of representatives for internal
subsets of Cantor space. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

theorem Viewer.fiber (U : Viewer B) (F i : Name B) :
    FiberSet_d U.model (U.proj (powerName B)) (U.proj F) (U.proj i)
      (U.proj (rowName F i).archive) := by
  intro x
  by_cases h : U.model.mem x (U.proj (powerName B))
  · rw [and_iff_right h]
    obtain ⟨t,rfl⟩ := U.all_bitSets h
    exact row_point F i U t
  exact iff_of_false (fun r => h ((rowName F i).archive_sub U _ r)) (fun a => h a.1)

theorem Viewer.fiber_eq (U : Viewer B) (F i : Name B) {X : U.model.Domain}
    (h : FiberSet_d U.model (U.proj (powerName B)) (U.proj F) (U.proj i) X) :
    X = U.proj (rowName F i).archive :=
  U.extensional.eq_of_same_members _ _ fun x => (h x).trans (U.fiber F i x).symm

theorem Viewer.total (U : Viewer B) (J : Type) (F : Name B) :
    TotalSet_d U.model (U.proj (powerName B)) (U.proj (labelsName B J)) (U.proj F)
      (U.proj (RealFamily.union (familyRows J F)).archive) := by
  intro x
  by_cases h : U.model.mem x (U.proj (powerName B))
  · rw [and_iff_right h]
    obtain ⟨t,rfl⟩ := U.all_bitSets h
    exact union_point J F U t
  exact iff_of_false (fun r => h ((RealFamily.union (familyRows J F)).archive_sub U _ r))
    (fun a => h a.1)

theorem Viewer.total_eq (U : Viewer B) (J : Type) (F : Name B) {X : U.model.Domain}
    (h : TotalSet_d U.model (U.proj (powerName B)) (U.proj (labelsName B J)) (U.proj F) X) :
    X = U.proj (RealFamily.union (familyRows J F)).archive :=
  U.extensional.eq_of_same_members _ _ fun x => (h x).trans (U.total J F x).symm

def Viewer.rowTest (U : Viewer B) (F i : U.model.Domain) :=
  ∀ X, FiberSet_d U.model (U.proj (powerName B)) F i X → U.allLaws X

def Viewer.haarRow (U : Viewer B) (F i : U.model.Domain) :=
  ∀ X, FiberSet_d U.model (U.proj (powerName B)) F i X → U.outer (U.proj (haarName B)) X

theorem Viewer.test_iff (U : Viewer B) (F i : Name B) :
    U.rowTest (U.proj F) (U.proj i) ↔ U.allLaws (U.proj (rowName F i).archive) :=
  ⟨fun h => h _ (U.fiber F i),fun h _ k => (U.fiber_eq _ _ k).symm ▸ h⟩

theorem Viewer.haar_iff (U : Viewer B) (F i : Name B) :
    U.haarRow (U.proj F) (U.proj i) ↔
      U.outer (U.proj (haarName B)) (U.proj (rowName F i).archive) :=
  ⟨fun h => h _ (U.fiber F i),fun h _ k => (U.fiber_eq _ _ k).symm ▸ h⟩

theorem test_visible (F i : Name B) :
    Visible (fun U => U.rowTest (U.proj F) (U.proj i)) :=
  (allLaws_visible (rowName F i).archive).congr fun U => (U.test_iff _ _).symm

theorem haarRow_visible (F i : Name B) :
    Visible (fun U => U.haarRow (U.proj F) (U.proj i)) :=
  (outer_visible _ (rowName F i).archive).congr fun U => (U.haar_iff _ _).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
