import InfinitaryCombinatorics.MAD.OmegaStar
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.TraceObstruction
import Mathlib.Topology.GDelta.Basic

/-!
# The locus of a chain in the Stone–Čech remainder

The clopen sets contained in a chain's locus correspond exactly to its
pseudointersections. A common point of two loci gives an infinite common
pseudointersection. This set need not belong to that particular point.
-/

namespace InfinitaryCombinatorics
open Set SetIdeal

namespace FreeUltra

/-- The free ultrafilters containing every level of A. -/
def chainLocus (A : ℕ → Set ℕ) : Set FreeUltra := {p | ∀ n, A n ∈ p.val}

variable {A B : ℕ → Set ℕ} {s : Set ℕ} {p : FreeUltra}

theorem mem_chainLocus : p ∈ chainLocus A ↔ ∀ n, A n ∈ p.val := Iff.rfl

theorem chainLocus_eq_iInter (A : ℕ → Set ℕ) :
    chainLocus A = ⋂ n, shadow (A n) :=
  by ext p; rw [mem_iInter]; rfl

theorem isClosed_chainLocus (A : ℕ → Set ℕ) : IsClosed (chainLocus A) := by
  rw [chainLocus_eq_iInter]
  exact isClosed_iInter fun n => (clopen (A n)).1

theorem isGδ_chainLocus (A : ℕ → Set ℕ) : IsGδ (chainLocus A) := by
  rw [chainLocus_eq_iInter]
  exact IsGδ.iInter_of_isOpen fun n => (clopen (A n)).2

theorem shadow_subset_chainLocus :
    shadow s ⊆ chainLocus A ↔ (chainPIdeal A).Small (· ∈ s) := by
  rw [chainLocus_eq_iInter,chainPIdeal_small]
  exact ⟨fun h n => shadow_subset.mp (h.trans (iInter_subset _ n)),
    fun h => subset_iInter fun n => shadow_subset.mpr (h n)⟩

/-- Every nonempty locus contains a nonempty basic clopen set. -/
theorem chainLocus_nonempty_iff :
    (chainLocus A).Nonempty ↔ ∃ s : Set ℕ, s.Infinite ∧ (chainPIdeal A).Small (· ∈ s) := by
  constructor
  · rintro ⟨q,hq⟩
    have all : ∀ a ∈ range A, a ∈ q.val := forall_mem_range.mpr (mem_chainLocus.mp hq)
    have cen : R0.Centered (range A) := by
      intro F sub fin _
      apply infinite (p := q)
      exact (Filter.biInter_mem fin).mpr fun a ha => all a (sub ha)
    obtain ⟨t,inf,sub⟩ := Invariants.countable_centered_pseudo (countable_range A) cen
    exact ⟨t,inf,(chainPIdeal_small A t).mpr (fun n => sub _ (mem_range_self n))⟩
  · rintro ⟨t,inf,small⟩
    exact (nonempty_iff.mpr inf).mono (shadow_subset_chainLocus.mpr small)

theorem chainLocus_nonempty (dec : Antitone A) (inf : ∀ n, (A n).Infinite) :
    (chainLocus A).Nonempty := by
  obtain ⟨t,ht,sub⟩ := MADTheory.diagonal_infinite dec inf
  exact chainLocus_nonempty_iff.mpr ⟨t,ht,(chainPIdeal_small A t).mpr sub⟩

/-- A point extending the dual of J misses the locus as soon as one
level is J-small. -/
theorem notMem_chainLocus_of_small {J : SetIdeal ℕ} {n : ℕ}
    (extendsDual : (p.val : Filter ℕ) ≤ dual J) (small : J.Small (· ∈ A n)) :
    p ∉ chainLocus A := by
  have h : (A n)ᶜ ∈ dual J := by rwa [mem_dual,compl_compl]
  exact fun hp => Ultrafilter.compl_mem_iff_notMem.mp
    (show (A n)ᶜ ∈ p.val from extendsDual h) (hp n)

/-- Orthogonality of the two ideals amounts to disjointness in ω*.
The equivalence works even for sequences that are not decreasing. -/
theorem orthogonal_chainPIdeal_iff :
    (∀ a : Set ℕ, (chainPIdeal A).Small (· ∈ a) →
      ∀ b : Set ℕ, (chainPIdeal B).Small (· ∈ b) → (a ∩ b).Finite) ↔
      Disjoint (chainLocus A) (chainLocus B) := by
  constructor
  · intro orth
    apply disjoint_left.mpr
    intro q ha hb
    let C (n : ℕ) := A n ∩ B n
    have mem : q ∈ chainLocus C := fun n => (q.val : Filter ℕ).inter_sets (ha n) (hb n)
    obtain ⟨t,inf,small⟩ := (chainLocus_nonempty_iff (A := C)).mp ⟨q,mem⟩
    have sub := (chainPIdeal_small C t).mp small
    have fa := (chainPIdeal_small A t).mpr fun n =>
      (sub n).trans (almostSubset_of_subset inter_subset_left)
    have fb := (chainPIdeal_small B t).mpr fun n =>
      (sub n).trans (almostSubset_of_subset inter_subset_right)
    exact inf (by simpa only [inter_self] using orth t fa t fb)
  · intro dis a ha b hb
    apply not_infinite.mp
    intro inf
    obtain ⟨q,hq⟩ := nonempty_iff.mpr inf
    have qa : q ∈ shadow a := shadow_subset.mpr (almostSubset_of_subset inter_subset_left) hq
    have qb : q ∈ shadow b := shadow_subset.mpr (almostSubset_of_subset inter_subset_right) hq
    exact disjoint_left.mp dis (shadow_subset_chainLocus.mpr ha qa)
      (shadow_subset_chainLocus.mpr hb qb)

end FreeUltra

theorem SetIdeal.chainPIdeal_small_iff_freeUltra (A : ℕ → Set ℕ) (s : Set ℕ) :
    (chainPIdeal A).Small (· ∈ s) ↔ ∀ p : FreeUltra, s ∈ p.val → ∀ n, A n ∈ p.val :=
  ⟨fun h p hp => FreeUltra.shadow_subset_chainLocus.mpr h (show p ∈ FreeUltra.shadow s from hp),
    fun h => FreeUltra.shadow_subset_chainLocus.mp fun p hp => h p hp⟩

theorem MADTheory.orthogonalIdeals_chainPIdeal_iff {ι : Type} (A : ι → ℕ → Set ℕ) :
    MADTheory.OrthogonalIdeals (fun i => chainPIdeal (A i)) ↔
      Pairwise (fun i j => Disjoint (FreeUltra.chainLocus (A i)) (FreeUltra.chainLocus (A j))) :=
  ⟨fun h i j ne => FreeUltra.orthogonal_chainPIdeal_iff.mp (h i j ne),
    fun h _ _ ne => FreeUltra.orthogonal_chainPIdeal_iff.mpr (h ne)⟩

end InfinitaryCombinatorics
