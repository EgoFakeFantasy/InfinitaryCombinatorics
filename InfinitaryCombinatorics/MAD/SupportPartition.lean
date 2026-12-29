import InfinitaryCombinatorics.MAD.SupportComponents
import Mathlib.Topology.Constructions

/-!
# Partitions after removing a finite set of labels

Restrict to the points with nonempty residual support. The finite bound
tests on this subspace still give Fσ sets, so the component partition
has exactly as many pieces as there are remaining labels.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set Cardinal

variable {P E : Type} [TopologicalSpace P]

theorem IsFσSet.preimage {Q : Type} [TopologicalSpace Q] {V : Set Q}
    (h : IsFσSet V) {f : P → Q} (hf : Continuous f) : IsFσSet (f ⁻¹' V) :=
  isFσSet_iff_isGδ_compl.mpr (IsGδ.preimage hf (isFσSet_iff_isGδ_compl.mp h))

/-- On a Gδ subspace the number of nonempty Fσ pieces equals the number
of labels occurring outside the finite exceptional set. -/
theorem support_partition_exact (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hclosed : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    {F : Set E} {T : Set P} (hf : F.Finite) (ht : IsGδ T)
    (hu : ¬ (⋃ p ∈ T, S p \ F).Countable)
    (hc : ∀ g, (⋃ p ∈ {p ∈ T | g ∈ S p \ F}, S p \ F).Countable) :
    ∃ (U : Set P) (I : Set E), IsGδ U ∧ #I = #(⋃ p ∈ T, S p \ F) ∧
      ∃ q : U → I, Function.Surjective q ∧ (∀ i, IsFσSet {p | q p = i}) ∧
        ∃ r : E → E, (∀ i, {x | r x = i}.Countable) ∧
          ∀ p : U, ∃ x ∈ S p.val \ F, r x = (q p).val := by
  let U := T ∩ {p | S p ⊆ F}ᶜ
  have hU : IsGδ U := ht.inter (isFσSet_iff_isGδ_compl.mp (hclosed F hf))
  let R (p : U) := S p.val \ F
  have ne (p : U) : (R p).Nonempty := sdiff_nonempty.mpr p.property.2
  have eq : (⋃ p : U, R p) = ⋃ p ∈ T, S p \ F := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p.val,p.property.1,hp⟩
    · intro hx
      obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
      have np : ¬ S p ⊆ F := fun h => hx.2 (h hx.1)
      exact mem_iUnion.mpr ⟨⟨p,hp,np⟩,hx⟩
  have count (g : E) : (⋃ p ∈ {p : U | g ∈ R p}, R p).Countable := by
    refine (hc g).mono ?_
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨p.val,⟨p.property.1,hp⟩,hx⟩
  have closed (G : Set E) (hG : G.Finite) : IsFσSet {p : U | R p ⊆ G} := by
    have test : {p : U | R p ⊆ G} = (Subtype.val : U → P) ⁻¹' {p | S p ⊆ F ∪ G} := by
      ext p
      exact sdiff_subset_iff
    rw [test]
    exact (hclosed _ (hf.union hG)).preimage continuous_subtypeVal
  obtain ⟨I,hI,hq⟩ := support_components R (fun p => (hfin p.val).sdiff)
    ne count closed (by rw [eq]; exact hu)
  rw [eq] at hI
  exact ⟨U,I,hU,hI,hq⟩

/-- The partition is uncountable and bounded in size by the full label set. -/
theorem support_partition (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hclosed : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    {F : Set E} {T : Set P} (hf : F.Finite) (ht : IsGδ T)
    (hu : ¬ (⋃ p ∈ T, S p \ F).Countable)
    (hc : ∀ g, (⋃ p ∈ {p ∈ T | g ∈ S p \ F}, S p \ F).Countable) :
    ∃ (U : Set P) (I : Set E), IsGδ U ∧ ¬ I.Countable ∧ #I ≤ #(⋃ p, S p) ∧
      ∃ q : U → I, Function.Surjective q ∧ ∀ i, IsFσSet {p | q p = i} := by
  obtain ⟨U,I,hU,hI,q,surj,reg,_⟩ := support_partition_exact S hfin hclosed hf ht hu hc
  refine ⟨U,I,hU,?_,?_,q,surj,reg⟩
  · intro hi
    exact hu (le_aleph0_iff_set_countable.mp (hI.ge.trans hi.le_aleph0))
  · rw [hI]
    refine mk_le_mk_of_subset ?_
    intro x hx
    obtain ⟨p,_,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨p,hx.1⟩

end InfinitaryCombinatorics.MADTheory
