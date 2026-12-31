import Formalizations.UniversalNull.CardinalLanguage
import Formalizations.UniversalNull.StandardBits

/-! Additivity using real traces and an actual union. Both the family
and its injections are sets of the model. No external enumeration of a
countable model can witness the internal upper bound. -/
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

variable (U : StandardWorld.{u})

abbrev StandardWorld.pairing := kpair_interpretation_l U.model U.extensional
  (KP.exists_pair U.kp)

abbrev StandardWorld.atMost (F a : U.model.Domain) :=
  U.model.CardinalLessOrEqual U.pairing F a

def StandardWorld.unionOf (F : U.model.Domain) : Set Bits :=
  ⋃ j : {Y // U.model.mem Y F}, U.traceBits j.val

def StandardWorld.breaks (I : Set Bits → Prop) (F : U.model.Domain) :=
  (∀ Y, U.model.mem Y F → U.model.MemberSubset Y U.P ∧ I (U.traceBits Y)) ∧
  ¬ I (U.unionOf F)

def StandardWorld.addsAt (I : Set Bits → Prop) (a : U.model.Domain) :=
  U.model.IsCardinal U.pairing a ∧
  (∃ F, U.atMost F a ∧ U.breaks I F) ∧
  ∀ i, U.model.mem i a → ∀ F, U.atMost F i → ¬ U.breaks I F

def StandardWorld.represents (N : U.model.Domain) (I : Set Bits → Prop) :=
  ∀ Y, U.model.mem Y N ↔ U.model.MemberSubset Y U.P ∧ I (U.traceBits Y)

theorem StandardWorld.trace_union {F X} (s : U.model.IsUnionOf X F) :
    U.traceBits X = U.unionOf F := by
  apply Set.ext
  intro x
  rw [StandardWorld.unionOf,mem_iUnion]
  constructor
  · rintro ⟨i,p,a,rfl⟩
    obtain ⟨Y,m,h⟩ := (s i).mp a
    exact ⟨⟨Y,m⟩,i,p,h,rfl⟩
  rintro ⟨⟨Y,m⟩,i,p,h,rfl⟩
  exact ⟨i,p,(s i).mpr ⟨Y,m,h⟩,rfl⟩

variable {U} {N F a : U.model.Domain} {I : Set Bits → Prop}

theorem StandardWorld.represents.breaks_iff (h : U.represents N I) :
    BadFamily_d U.model N F ↔ U.breaks I F := by
  constructor
  · rintro ⟨all,X,g,k⟩
    refine ⟨fun Y m => (h _).mp (all Y m),fun e => k ((h X).mpr ⟨?_,?_⟩)⟩
    · intro i l
      obtain ⟨Y,m,t⟩ := (g i).mp l
      exact ((h _).mp (all _ m)).1 i t
    rwa [U.trace_union g]
  rintro ⟨all,bad⟩
  obtain ⟨X,s⟩ := KP.exists_union U.kp F
  refine ⟨fun Y m => (h _).mpr (all Y m),X,s,fun t => bad ?_⟩
  rw [← U.trace_union (X := X) s]
  exact ((h _).mp t).2

theorem StandardWorld.represents.minimum_iff (h : U.represents N I) :
    LeastBad_d U.pairing N a ↔ U.addsAt I a := by
  unfold LeastBad_d BadSize_d StandardWorld.addsAt StandardWorld.atMost
  simp only [h.breaks_iff]

theorem StandardWorld.addsAt.closure {i} (h : U.addsAt I a) (l : U.model.mem i a)
    (e : U.atMost F i) (k : ∀ Y, U.model.mem Y F →
      U.model.MemberSubset Y U.P ∧ I (U.traceBits Y)) : I (U.unionOf F) :=
  Classical.byContradiction fun n => h.2.2 i l F e ⟨k,n⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
