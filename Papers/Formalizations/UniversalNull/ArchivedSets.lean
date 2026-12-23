import Formalizations.UniversalNull.PowerNames

/-! Arbitrary subsets of the internal Cantor space, without any
definability or measurability restriction. -/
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

def RealFamily.archive (A : RealFamily B) : Name B :=
  .mk (ℕ → B) bitSet A.val

def readSet (F : Name B) : RealFamily B where
  val x := Name.mem (bitSet x) F
  change x y := by
    rw [← bitSet_eq,Name.symm]
    exact Name.mem_left _ _ _

theorem RealFamily.extensional {X Y : RealFamily B}
    (h : ∀ x, X.val x = Y.val x) : X = Y := by
  have e := funext h
  cases X; cases Y
  congr

theorem RealFamily.archive_mem (A : RealFamily B) (x : ℕ → B) :
    Name.mem (bitSet x) A.archive = A.val x := by
  apply mem_written
  intro U i j h hi
  rw [U.eq,bitSet_eq] at h
  exact U.mono ((U.inf _ _).mpr ⟨h,hi⟩) (A.change _ _)

theorem RealFamily.archive_sub (A : RealFamily B) (U : Viewer B) :
    U.model.MemberSubset (U.proj A.archive) (U.proj (powerName B)) := by
  intro a
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.mem,U.mem,powerName,Boolean.mem_family]
  exact fun h => U.mono h (iSup_mono fun _ => inf_le_right)

theorem RealFamily.archive_point (A : RealFamily B) (U : Viewer B) (x : ℕ → B) :
    U.model.mem (U.proj (bitSet x)) (U.proj A.archive) ↔ U.holds (A.val x) := by
  rw [U.mem,A.archive_mem]

theorem Viewer.as_archive (U : Viewer B) (F : Name B)
    (h : U.model.MemberSubset (U.proj F) (U.proj (powerName B))) :
    U.proj F = U.proj (readSet F).archive := by
  apply U.extensional.eq_of_same_members
  intro a
  by_cases ha : U.model.mem a (U.proj (powerName B))
  · obtain ⟨x,rfl⟩ := U.all_bitSets ha
    rw [RealFamily.archive_point]
    exact U.mem _ _
  exact iff_of_false (fun e => ha (h a e))
    (fun e => ha ((readSet F).archive_sub U a e))

theorem RealFamily.archive_all (U : Viewer B) (A : U.model.Domain)
    (h : U.model.MemberSubset A (U.proj (powerName B))) :
    ∃ X : RealFamily B, A = U.proj X.archive := by
  obtain ⟨F,rfl⟩ := U.onto A
  exact ⟨_,U.as_archive F h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
