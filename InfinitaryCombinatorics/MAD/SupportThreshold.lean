import InfinitaryCombinatorics.MAD.SupportCompactPartition
import InfinitaryCombinatorics.MAD.SupportFusion
import InfinitaryCombinatorics.MAD.SupportPartition
import InfinitaryCombinatorics.MAD.SupportColors

/-!
# A compact partition lower bound for finite supports

A Polish parameter space carries a finite set of labels at each point.
If the single-label tests are Gδ and containment in a fixed finite set
is Fσ, then uncountably many labels force at least the compact partition
number. Only the tests are assumed definable, not the label set.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

variable {P E : Type} [TopologicalSpace P] [PolishSpace P]

theorem compactPartitionNumber_le_of_polish_fibers (q : P → E)
    (hf : ∀ i, IsFσSet {p | q p = i}) (hu : ¬ (range q).Countable) :
    compactPartitionNumber ≤ #E := by
  obtain ⟨d,hd,_,inj⟩ := exists_continuous_injOn_finite_codes q hu
  exact compactPartitionNumber_le_of_fsigma_fibers (q ∘ d) (fun i => (hf i).preimage hd) inj

theorem compactPartitionNumber_le_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hu : ¬ (⋃ p, S p).Countable) : compactPartitionNumber ≤ #(⋃ p, S p) := by
  obtain ⟨F,T,fin,gt,many,deg⟩ := support_local S hfin hh hu
  obtain ⟨U,I,hU,hI,b,q,surj,fib⟩ := support_partition S hfin hf fin gt many deg
  have : PolishSpace U := hU.polishSpace
  refine (compactPartitionNumber_le_of_polish_fibers q fib ?_).trans b
  rw [surj.range_eq]
  intro h
  exact hI (countable_coe_iff.mp (countable_univ_iff.mp h))

theorem countable_support_of_lt_compactPartitionNumber (S : P → Set E)
    (hfin : ∀ p, (S p).Finite) (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (small : #(⋃ p, S p) < compactPartitionNumber) : (⋃ p, S p).Countable := by
  by_contra hu
  exact small.not_ge (compactPartitionNumber_le_support S hfin hh hf hu)

end InfinitaryCombinatorics.MADTheory
