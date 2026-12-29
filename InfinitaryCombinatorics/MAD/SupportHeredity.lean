import InfinitaryCombinatorics.MAD.SupportClosedCopy
import InfinitaryCombinatorics.MAD.SupportSpread

/-!
# Bounding finite supports on metrizable spaces without closed crowded countable sets

Only the Fσ tests for containment in finite sets are used. The labels
themselves carry no topology. In particular an individual hit need not
be a Gδ set. The size of a base controls the answer below 𝔡.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants TopologicalSpace

variable {P E : Type} [TopologicalSpace P] [MetrizableSpace P]
  {μ : Cardinal.{0}} {B : Set (Set P)}

theorem support_le_of_lt_dominatingNumber (hs : ScatteredCountableClosed P)
    (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hb : IsTopologicalBasis B) (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ)
    (hu : #(⋃ p, S p) < dominatingNumber) : #(⋃ p, S p) ≤ μ := by
  by_contra! large
  obtain ⟨D,ne,crowded,thin⟩ := exists_preperfect_support S hfin hb hμ hB large
  let R := ⋃ p, S p
  let F (t : Finset R) := Subtype.val '' (t : Set R)
  let C (t : Finset R) := {p | S p ⊆ F t}
  have cover (p : P) : ∃ i, p ∈ C i := by
    have ht := (hfin p).preimage (Subtype.val_injective (p := fun a => a ∈ R)).injOn
    refine ⟨ht.toFinset,fun e he => ?_⟩
    exact ⟨⟨e,mem_iUnion.mpr ⟨p,he⟩⟩,ht.mem_toFinset.mpr he,rfl⟩
  have small := (mk_finset_support_le S hμ large).trans_lt hu
  obtain ⟨W,_,hw,count,wn,perf⟩ := exists_closed_crowded_of_small_cover ne crowded
    C small cover (fun t => hf _ (t.finite_toSet.image _))
      (fun t => thin _ (t.finite_toSet.image _))
  exact hs W hw count wn perf

theorem countable_support_of_lt_dominatingNumber [SecondCountableTopology P]
    (hs : ScatteredCountableClosed P) (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hu : #(⋃ p, S p) < dominatingNumber) : (⋃ p, S p).Countable := by
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis P
  exact le_aleph0_iff_set_countable.mp
    (support_le_of_lt_dominatingNumber hs S hfin hf hb le_rfl hB.le_aleph0 hu)

end InfinitaryCombinatorics.MADTheory
