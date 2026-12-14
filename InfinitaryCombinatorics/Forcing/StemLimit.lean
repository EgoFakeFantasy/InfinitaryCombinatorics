import InfinitaryCombinatorics.Forcing.StemInteraction

/-! Bounded-stage reading for all families shorter than the cofinality.
Use the same coordinate to handle an entire list of earlier names. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] {R : ℕ → ℕ → Prop} (C : Presentation I R)

variable [Nonempty I] [NoMaxOrder I]

theorem read_family (unc : ℵ₀ < Order.cof I)
    {J : Type} (small : #J < Order.cof I) (v : J → ℕ → ℕ → C.Algebra)
    (hv : ∀ j, PartitionName (v j)) : ∃ i, ∀ j, C.Earlier i (v j) := by
  have bound (U : Set I) (l : #U < Order.cof I) : ∃ i, ∀ j ∈ U, j < i := by
    by_contra! bad
    exact l.not_ge (Order.cof_le bad)
  have dir : CountablyDirectedStages C.inc := by
    intro U count
    obtain ⟨i,h⟩ := bound U ((le_aleph0_iff_set_countable.mpr count).trans_lt unc)
    exact ⟨i,fun j hj => C.nested (h j hj).le⟩
  have cc := (knaster C.final_eq).ccc.completion
  choose idx w hw eq using fun j => C.dense.read_name dir cc
    (fun i => (C.projection i).injective) (hv j)
  obtain ⟨i,h⟩ := bound (range idx) (mk_range_le.trans_lt small)
  exact ⟨i,fun j n a => C.nested (h (idx j) (mem_range_self j)).le ⟨w j n a,eq j n a⟩⟩

theorem tail_pair (large : Stem.AllowsLarge R) (unc : ℵ₀ < Order.cof I)
    (reg : Order.cof I = #I) (f : ℕ → ℕ) (free : ∀ b m, ∃ a > m, ¬ R (f a) b) :
    TailPair C.Algebra (fun _ => R) #I #I := by
  let g (i : I) := mapName (E := fun _ => ℕ) (fun _ => f) (C.real i)
  have hg (i : I) : PartitionName (g i) := (C.partition large i).map _
  have one : #ℕ < Order.cof I := mk_nat.trans_lt unc
  refine ⟨⟨⟨range g,mk_range_le,forall_mem_range.mpr hg,?_⟩,?_⟩,
    ⟨⟨range C.real,mk_range_le,forall_mem_range.mpr (C.partition large),?_⟩,?_⟩⟩
  · intro v hv
    obtain ⟨i,h⟩ := C.read_family unc one (fun _ => v) (fun _ => hv)
    exact bot_unique ((iInf_le_of_le (g i) (iInf_le _ (mem_range_self i))).trans_eq
      (C.escape large hv (h 0) R f free))
  · intro J small v hv
    obtain ⟨i,h⟩ := C.read_family unc (small.trans_eq reg.symm) v hv
    exact ⟨_,C.partition large i,fun j => C.meets (hv j) (h j)⟩
  · intro v hv
    obtain ⟨i,h⟩ := C.read_family unc one (fun _ => v) (fun _ => hv)
    exact top_unique (le_iSup_of_le (C.real i) (le_iSup_of_le (mem_range_self i)
      (C.meets hv (h 0)).ge))
  intro J small v hv
  obtain ⟨i,h⟩ := C.read_family unc (small.trans_eq reg.symm) v hv
  exact ⟨_,hg i,fun j => C.escape large (hv j) (h j) R f free⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
