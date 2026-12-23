import Formalizations.UniversalNull.RigidIdeals

/-! Recover a small set of indices from any internal family of real
sets, and read the union of the family without measurability hypotheses. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {U : Viewer Prop} {F N H K : U.model.Domain} {L : SetIdeal Bits}

abbrev Viewer.tracedFamily (U : Viewer Prop) (F : U.model.Domain) :=
  {X : Set Bits // U.model.mem (U.storeSet X) F}

abbrev Viewer.onlyReals (U : Viewer Prop) (F : U.model.Domain) :=
  ∀ Y, U.model.mem Y F → U.model.MemberSubset Y (U.proj (powerName Prop))

theorem Viewer.store_inj (U : Viewer Prop) : Function.Injective U.storeSet := by
  intro X Y e
  simpa only [Viewer.trace_store] using congrArg U.traceBits e

theorem Viewer.real_inj (U : Viewer Prop) : Function.Injective U.realPoint := by
  intro x y e
  funext n
  apply Bool.eq_iff_iff.mpr
  have k (t : Bits) : U.model.mem (U.proj (checkNat n)) (U.realPoint t) ↔ t n = true := by
    rw [Viewer.realPoint,U.bit_mem,plainBits_point]
  rw [← k,← k,e]

theorem Viewer.codesIdeal.family (h : U.codesIdeal N L) (g : U.model.MemberSubset F N) :
    U.onlyReals F := fun y a => ((h y).mp (g y a)).1

theorem Viewer.family_trace (a : U.onlyReals F) (Y : U.model.Domain) :
    U.model.mem Y F ↔ ∃ j : U.tracedFamily F, Y = U.storeSet j.val := by
  refine ⟨fun m => ?_,?_⟩
  · have k := U.store_trace (a Y m)
    exact ⟨⟨U.traceBits Y,by rwa [k]⟩,k.symm⟩
  rintro ⟨j,rfl⟩
  exact j.property

theorem Viewer.trace_union {J : Type} (g : J → Set Bits)
    (a : ∀ Y, U.model.mem Y H ↔ ∃ j, Y = U.storeSet (g j)) :
    U.model.IsUnionOf (U.storeSet (⋃ j, g j)) H := by
  intro t
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := U.all_plain (U.store_sub _ _ h)
    obtain ⟨i,k⟩ := mem_iUnion.mp ((U.mem_storeSet _ x).mp h)
    exact ⟨_,(a _).mpr ⟨i,rfl⟩,(U.mem_storeSet _ _).mpr k⟩
  rintro ⟨Y,m,k⟩
  obtain ⟨i,rfl⟩ := (a _).mp m
  obtain ⟨x,rfl⟩ := U.all_plain (U.store_sub _ _ k)
  exact (U.mem_storeSet _ _).mpr (mem_iUnion.mpr ⟨i,(U.mem_storeSet _ _).mp k⟩)

theorem Viewer.codesIdeal.bad (h : U.codesIdeal N L) (e : BadFamily_d U.model N F) :
    FailsUnion L (U.tracedFamily F) := by
  obtain ⟨a,X,b,k⟩ := e
  let g (i : U.tracedFamily F) := i.val
  refine ⟨g,fun i => (h.entry _).mp (a _ i.property),fun m => k ?_⟩
  have u := Viewer.trace_union g (Viewer.family_trace (h.family a))
  have d : X = U.storeSet (⋃ i, g i) :=
    U.extensional.eq_of_same_members _ _ fun y => (b y).trans (u y).symm
  rw [d]
  exact (h.entry _).mpr m

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
