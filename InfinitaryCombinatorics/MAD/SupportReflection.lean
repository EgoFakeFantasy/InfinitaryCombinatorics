import InfinitaryCombinatorics.MAD.SupportAvoidCover
import InfinitaryCombinatorics.MAD.SupportSpread
import InfinitaryCombinatorics.MAD.SupportThreshold

/-!
# Compact reflection of large finite supports

Above the weight of a completely metrizable space, a family of finite
supports already uses many labels on one copy of Cantor space. The Fσ
containment tests suffice for the bound by 𝔡. With Gδ single-label tests,
the bound improves to the compact partition number.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants TopologicalSpace

variable {P E : Type}

/-- A gap code outside all finite bounds would contradict finiteness of
its own support. No regularity of the single-label tests is needed here. -/
theorem dominatingNumber_le_of_thin_finiteOnes (T : (ℕ → Bool) → Set E)
    (hfin : ∀ x, (T x).Finite)
    (hf : ∀ F : Set E, F.Finite → IsFσSet {x | T x ⊆ F})
    (thin : ∀ F : Set E, F.Finite → ({x | T x ⊆ F} ∩ FiniteOnes).Finite) :
    dominatingNumber ≤ #(⋃ x, T x) := by
  refine le_of_not_gt fun small => ?_
  let R := ⋃ x, T x
  have size : #(Finset R) < dominatingNumber := by
    rcases le_or_gt #R ℵ₀ with h | h
    · have : Countable R := mk_le_aleph0_iff.mp h
      exact (mk_le_aleph0_iff.mpr inferInstance).trans_lt
        (aleph0_lt_boundingNumber.trans_le bounding_le_dominating)
    exact (mk_finset_support_le T le_rfl h).trans_lt small
  let F (t : Finset R) := Subtype.val '' (t : Set R)
  let C (t : Finset R) := {x | T x ⊆ F t}
  obtain ⟨g,avoid⟩ := exists_gap_bound_avoiding C size
    (fun t => hf _ (t.finite_toSet.image _)) (fun t => thin _ (t.finite_toSet.image _))
  obtain ⟨x,hx⟩ := supportGapHomeomorph.surjective g
  have ht := (hfin x.val).preimage (Subtype.val_injective (p := fun a => a ∈ R)).injOn
  apply avoid x (fun n => (congrFun hx n).ge) ht.toFinset
  intro e he
  exact ⟨⟨e,mem_iUnion.mpr ⟨x.val,he⟩⟩,ht.mem_toFinset.mpr he,rfl⟩

variable [TopologicalSpace P] [IsCompletelyMetrizableSpace P]
  {B : Set (Set P)} {μ : Cardinal.{0}}

/-- Finite-support codes land in a preperfect set on which each finite
bound holds at only finitely many points. -/
theorem exists_cantor_dominating_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hb : IsTopologicalBasis B) (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ)
    (hu : μ < #(⋃ p, S p)) :
    ∃ d : (ℕ → Bool) → P, Continuous d ∧ Function.Injective d ∧
      dominatingNumber ≤ #(⋃ x, S (d x)) := by
  let := upgradeIsCompletelyMetrizable P
  obtain ⟨D,ne,crowded,thin⟩ := exists_preperfect_support S hfin hb hμ hB hu
  obtain ⟨d,hd,inj,into⟩ := SupportColors.tree crowded ne
  refine ⟨d,hd,inj,dominatingNumber_le_of_thin_finiteOnes (S ∘ d) (fun x => hfin (d x))
    (fun F hF => (hf F hF).preimage hd) ?_⟩
  intro F hF
  apply (thin F hF).of_injOn (f := d) _ inj.injOn
  exact fun x hx => ⟨into x hx.2,hx.1⟩

/-- The compact partition bound holds on one continuously embedded Cantor space. -/
theorem exists_cantor_large_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hb : IsTopologicalBasis B) (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ)
    (hu : μ < #(⋃ p, S p)) :
    ∃ d : (ℕ → Bool) → P, Continuous d ∧ Function.Injective d ∧
      compactPartitionNumber ≤ #(⋃ x, S (d x)) := by
  obtain ⟨d,hd,inj,large⟩ := exists_cantor_dominating_support S hfin hf hb hμ hB hu
  have : PolishSpace (ℕ → Bool) := by constructor
  refine ⟨d,hd,inj,compactPartitionNumber_le_support (S ∘ d) (fun x => hfin (d x))
    (fun e => IsGδ.preimage hd (hh e)) (fun F hF => (hf F hF).preimage hd) ?_⟩
  intro count
  exact (aleph0_lt_boundingNumber.trans_le bounding_le_dominating).not_ge
    (large.trans count.le_aleph0)

/-- A compact subset of the original parameter space witnesses the same lower bound. -/
theorem exists_compact_large_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hb : IsTopologicalBasis B) (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ)
    (hu : μ < #(⋃ p, S p)) :
    ∃ K : Set P, IsCompact K ∧ compactPartitionNumber ≤ #(⋃ p ∈ K, S p) := by
  obtain ⟨d,hd,_,large⟩ := exists_cantor_large_support S hfin hh hf hb hμ hB hu
  refine ⟨range d,isCompact_range hd,large.trans (mk_le_mk_of_subset ?_)⟩
  intro e he
  obtain ⟨x,hx⟩ := mem_iUnion.mp he
  exact mem_iUnion₂.mpr ⟨d x,mem_range_self x,hx⟩

end InfinitaryCombinatorics.MADTheory
