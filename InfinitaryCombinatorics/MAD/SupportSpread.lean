import Mathlib.Data.Set.Finite.Powerset
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Perfect

/-!
# Preperfect sets of distinct finite supports

Keep one representative per support. Deleting the points in basic open
sets with at most μ representatives removes at most μ points altogether.
Every remaining point is an accumulation point of the remaining set.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set Cardinal TopologicalSpace

variable {P E : Type} {μ : Cardinal.{0}}

/-- The finite subsets of a sufficiently large label set cost no extra
cardinality. -/
theorem mk_finset_support_le (S : P → Set E) (hμ : ℵ₀ ≤ μ)
    (hu : μ < #(⋃ p, S p)) : #(Finset (⋃ p, S p)) ≤ #(⋃ p, S p) := by
  have : Infinite (⋃ p, S p) := aleph0_le_mk_iff.mp (hμ.trans hu.le)
  exact (mk_finset_of_infinite _).le

/-- More than μ labels in finite supports require more than μ supports. -/
theorem lt_mk_range_of_finite_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hμ : ℵ₀ ≤ μ) (hu : μ < #(⋃ p, S p)) : μ < #(range S) := by
  refine lt_of_not_ge fun h => hu.not_ge ?_
  rw [← sUnion_range S]
  refine (mk_sUnion_le _).trans (Cardinal.mul_le_of_le hμ h (ciSup_le' ?_))
  intro t
  obtain ⟨p,hp⟩ := t.property
  change #t.val ≤ μ
  rw [← hp]
  exact (hfin p).countable.le_aleph0.trans hμ

variable [TopologicalSpace P] {B : Set (Set P)}

/-- A set larger than an infinite bound on the size of a basis has a
nonempty subset without isolated points. -/
theorem exists_preperfect_subset_of_small_basis (hb : IsTopologicalBasis B)
    (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ) {R : Set P} (hr : μ < #R) :
    ∃ D ⊆ R, D.Nonempty ∧ Preperfect D := by
  let A := {U ∈ B | #(U ∩ R : Set P) ≤ μ}
  let G := ⋃ U ∈ A, U ∩ R
  have ha : #A ≤ μ := (mk_le_mk_of_subset (show A ⊆ B from fun _ h => h.1)).trans hB
  have hg : #G ≤ μ :=
    (mk_biUnion_le (fun U => U ∩ R) A).trans
      (Cardinal.mul_le_of_le hμ ha (ciSup_le' fun U : A => U.property.2))
  refine ⟨R \ G,sdiff_subset,sdiff_nonempty_of_mk_lt_mk (hg.trans_lt hr),?_⟩
  rw [preperfect_iff_nhds]
  intro x hx V hV
  obtain ⟨U,hU,hxU,hUV⟩ := hb.mem_nhds_iff.mp hV
  have large : μ < #(U ∩ R : Set P) := by
    refine lt_of_not_ge fun h => hx.2 ?_
    exact mem_iUnion₂.mpr ⟨U,⟨hU,h⟩,hxU,hx.1⟩
  have small : #(insert x G : Set P) ≤ μ :=
    mk_insert_le.trans (Cardinal.add_le_of_le hμ hg (one_le_aleph0.trans hμ))
  obtain ⟨y,hy,hy'⟩ := sdiff_nonempty_of_mk_lt_mk (small.trans_lt large)
  exact ⟨y,⟨hUV hy.1,hy.2,fun h => hy' (mem_insert_iff.mpr (.inr h))⟩,
    fun e => hy' (mem_insert_iff.mpr (.inl e))⟩

/-- A preperfect set on which each finite bound on the support holds
at only finitely many points. The support map need not be continuous. -/
theorem exists_preperfect_support (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hb : IsTopologicalBasis B) (hμ : ℵ₀ ≤ μ) (hB : #B ≤ μ)
    (hu : μ < #(⋃ p, S p)) :
    ∃ D : Set P, D.Nonempty ∧ Preperfect D ∧
      ∀ F : Set E, F.Finite → (D ∩ {p | S p ⊆ F}).Finite := by
  obtain ⟨R,hR,inj⟩ := exists_image_eq_injOn_of_subset_range
    (Subset.rfl : range S ⊆ range S)
  have hr : μ < #R := by
    rw [← mk_image_eq_of_injOn S R inj, hR]
    exact lt_mk_range_of_finite_support S hfin hμ hu
  obtain ⟨D,hD,ne,perf⟩ := exists_preperfect_subset_of_small_basis hb hμ hB hr
  refine ⟨D,ne,perf,fun F hf => ?_⟩
  refine Set.Finite.of_injOn (f := S) ?_ (inj.mono (inter_subset_left.trans hD)) hf.powerset
  exact fun _ h => h.2

end InfinitaryCombinatorics.MADTheory
