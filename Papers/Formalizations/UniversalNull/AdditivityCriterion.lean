import Formalizations.UniversalNull.ClopenCovers
import InfinitaryCombinatorics.Invariants.Ideal

/-! The repository's cardinal invariant is the minimum cardinal of
a family of small sets with positive union. This comparison uses
one arbitrary index set. No regularity or preservation of its
cardinality is needed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace
variable {M : Type u} [CompleteBooleanAlgebra M] {μ : Measure Bits}

open Cardinal SetIdeal Invariants

variable {Z : Type u} {K L : SetIdeal Z}

def FailsUnion (K : SetIdeal Z) (I : Type u) :=
  ∃ f : I → Set Z, (∀ i, K.Small (· ∈ f i)) ∧ ¬ K.Small (· ∈ ⋃ i, f i)

def ClosedUnion (K : SetIdeal Z) (I : Type u) :=
  ∀ f : I → Set Z, (∀ i, K.Small (· ∈ f i)) → K.Small (· ∈ ⋃ i, f i)

theorem FailsUnion.upper {I : Type u} (h : FailsUnion K I) : additivity K ≤ #I := by
  obtain ⟨f,k,g⟩ := h
  have e : AddWitness K (range f) := by
    constructor
    · rintro _ ⟨i,rfl⟩
      exact k i
    rw [sUnion_range]
    exact g
  exact (minimumSize_le e).trans mk_range_le

theorem ClosedUnion.lower {I : Type u} (h : ClosedUnion K I) (d : Admissible K) :
    #I < additivity K := by
  obtain ⟨A,k,g⟩ := minimum_add d
  rw [← g]
  apply lt_of_not_ge
  intro m
  obtain ⟨i⟩ := (show Nonempty (A ↪ I) from m)
  haveI : Nonempty A := by
    by_contra n
    apply k.2
    apply K.subset_small K.empty_small
    rintro x ⟨W,a,_⟩
    exact (n ⟨⟨W,a⟩⟩).elim
  let f (j : I) := (Function.invFun i j).val
  have z := h f (fun j => k.1 _ (Function.invFun i j).property)
  apply k.2
  apply K.subset_small z
  rintro x ⟨W,a,b⟩
  let t : A := ⟨W,a⟩
  apply mem_iUnion.mpr
  refine ⟨i t,?_⟩
  rw [show f (i t) = W from congrArg Subtype.val (Function.leftInverse_invFun i.injective t)]
  exact b

theorem strict_add_iff (k : Admissible K) (l : Admissible L) :
    additivity K < additivity L ↔ ∃ I : Type u, FailsUnion K I ∧ ClosedUnion L I := by
  refine ⟨fun h => ?_,fun ⟨_,a,b⟩ => a.upper.trans_lt (b.lower l)⟩
  obtain ⟨A,a,e⟩ := minimum_add k
  refine ⟨A,⟨fun t => t.val,fun t => a.1 _ t.property,?_⟩,?_⟩
  · intro g
    apply a.2
    apply K.subset_small g
    rintro _ ⟨W,t,b⟩
    exact mem_iUnion.mpr ⟨⟨W,t⟩,b⟩
  exact (completeBelow_iff_add l _).mpr le_rfl (e.trans_lt h)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
