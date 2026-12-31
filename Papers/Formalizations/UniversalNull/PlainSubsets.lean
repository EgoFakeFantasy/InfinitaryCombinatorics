import Formalizations.UniversalNull.WindowClosure
import Formalizations.UniversalNull.WindowValues
import Formalizations.UniversalNull.TrivialBits
import Formalizations.UniversalNull.PlainGraphs

/-! Every internal subset of the real space in the ordinary quotient
is recovered from its trace on the actual bit sequences and conversely. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable (U : Viewer Prop) {J : Type}

def Viewer.realPoint (x : Bits) := U.proj (bitSet (plainBits Prop x))

theorem Viewer.real_mem (x : Bits) :
    U.model.mem (U.realPoint x) (U.proj (powerName Prop)) :=
  U.in_family bitSet _

theorem Viewer.all_plain {t} (h : U.model.mem t (U.proj (powerName Prop))) :
    ∃ x : Bits, t = U.realPoint x := by
  obtain ⟨a,rfl⟩ := U.all_bitSets h
  refine ⟨truthBits a,?_⟩
  change U.proj (bitSet a) = U.proj (bitSet (truthBits.symm (truthBits a)))
  rw [Equiv.symm_apply_apply]

theorem Viewer.real_prefix (k : ℕ) (x y : Bits) :
    SamePrefix_d U.model (U.proj (checkNat k)) (U.realPoint x) (U.realPoint y) ↔
      SameThrough k x y := by
  rw [Viewer.realPoint,Viewer.realPoint,U.prefix_eq,plainBits_point,plainBits_point]

def Viewer.traceBits (a : U.model.Domain) : Set Bits := {x | U.model.mem (U.realPoint x) a}

def Viewer.storeSet (A : Set Bits) := U.proj (plainName A).archive

theorem Viewer.store_sub (A : Set Bits) :
    U.model.MemberSubset (U.storeSet A) (U.proj (powerName Prop)) :=
  (plainName A).archive_sub U

theorem Viewer.mem_storeSet (A : Set Bits) (x : Bits) :
    U.model.mem (U.realPoint x) (U.storeSet A) ↔ x ∈ A := by
  rw [Viewer.realPoint,Viewer.storeSet,RealFamily.archive_point,U.holds_prop]
  change truthBits (truthBits.symm x) ∈ A ↔ _
  rw [Equiv.apply_symm_apply]

theorem Viewer.trace_store (A : Set Bits) : U.traceBits (U.storeSet A) = A :=
  Set.ext fun x => U.mem_storeSet A x

theorem Viewer.trace_injective {X Y : U.model.Domain}
    (h : U.model.MemberSubset X (U.proj (powerName Prop)))
    (k : U.model.MemberSubset Y (U.proj (powerName Prop)))
    (e : U.traceBits X = U.traceBits Y) : X = Y := by
  refine U.extensional.eq_of_same_members _ _ fun t => ?_
  by_cases m : U.model.mem t (U.proj (powerName Prop))
  · obtain ⟨x,rfl⟩ := U.all_plain m
    exact Set.ext_iff.mp e x
  exact iff_of_false (fun u => m (h t u)) (fun u => m (k t u))

theorem Viewer.store_trace {X : U.model.Domain}
    (h : U.model.MemberSubset X (U.proj (powerName Prop))) :
    U.storeSet (U.traceBits X) = X :=
  U.trace_injective (U.store_sub _) h (U.trace_store _)

theorem Viewer.trace_windowName (W : Window) :
    U.traceBits (U.proj (windowName Prop W)) = (W : Set Bits) :=
  Set.ext fun x => U.ground_mem x W

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
