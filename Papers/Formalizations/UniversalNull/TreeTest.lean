import Formalizations.UniversalNull.JointTests
import Formalizations.UniversalNull.StoneCodes

/-! Pointwise membership for a possibly new compact name over the
upper algebra. The graph of the name is read with the same ultrafilter
as the map code. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v w : Extension μ M} {E F : Set (Point M × Ω)}

theorem JointSet.diffBit {g : Point M × Ω → Bool}
    (h : JointSet v {p | g p = true}) (d : Bool) :
    JointSet (disagreeBit d v) {p | g p ≠ d} := by
  cases d
  · simpa only [disagreeBit,if_neg Bool.false_ne_true,Bool.not_eq_false] using h
  exact h.compl

theorem JointSet.tree {x : ℕ → Extension μ M} (g : Point M × Ω → Bits)
    (h : ∀ n, JointSet (x n) {p | g p n = true}) (K : CompactTree M) :
    JointSet (inTree (pushTree (extend μ M) K) x) {p | g p ∈ branches K p.1} := by
  let R (n : ℕ) (s : Fin n → Bool) (i : Fin n) := {p | g p i ≠ s i}
  let U (n : ℕ) (s : Fin n → Bool) :=
    (Prod.fst ⁻¹' traceSet (K n s) : Set (Point M × Ω)) ∪ ⋃ i, R n s i
  have e : {p | g p ∈ branches K p.1} = ⋂ n, ⋂ s, U n s := by
    ext p
    simp only [mem_setOf_eq,branches,mem_iInter,U,mem_union,mem_preimage,traceSet,mem_iUnion,R]
    constructor
    · intro a n s
      by_cases l : ∃ i : Fin n, g p i.val ≠ s i
      · exact Or.inr l
      push Not at l
      have es : restrictBits n (g p) = s := funext l
      exact Or.inl (es ▸ a n)
    intro a n
    exact (a n (restrictBits n (g p))).resolve_right (by rintro ⟨i,b⟩; exact b rfl)
  rw [e]
  exact JointSet.all fun n => JointSet.all fun s => (JointSet.old μ (K n s)).union
    (JointSet.any fun i => (h i.val).diffBit (s i))

variable (P : CantorCode M) (K : CompactTree M)

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


def CantorCode.testTree : Extension (inputs b a Unit) M :=
  zeroEvent b a M ⊓ inTree (pushTree (extend (inputs b a Unit) M) K) (P.run b a)

def treeSet : Set (Point M × (Unit → Input)) :=
  {p | (p.2 ()).1 = 0 ∧ applyCode P.val p ∈ branches K p.1}

theorem CantorCode.tree_read : JointSet (P.testTree K b a) (treeSet P K) :=
  (JointSet.input zeroKeys_meas).inter
    (JointSet.tree (applyCode P.val) (fun n => ⟨code_test P.meas n,rfl⟩) K)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
