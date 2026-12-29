import InfinitaryCombinatorics.MAD.OmegaStar
import InfinitaryCombinatorics.Invariants.PseudoIntersection
import Mathlib.Data.Nat.Pairing

/-!
# Closed selections in the ultrafilter remainder

Suppose every infinite set has an infinite subset whose shadow lies
in one of the given closed sets. A missed point then yields a centered
family with no infinite pseudointersection. Below 𝔭 the closed sets
cover the remainder, but a finite subcover need not exist.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set Cardinal Invariants

variable {ι : Type} {F : ι → Set FreeUltra}

/-- Separate the missed point from each closed set by a basic clopen.
A pseudointersection of the resulting neighborhoods would give a
nonempty basic clopen disjoint from every member of the family. -/
theorem pseudoIntersectionNumber_le_of_missed_point
    (closed : ∀ i, IsClosed (F i))
    (pick : ∀ s : Set ℕ, s.Infinite → ∃ i, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ F i)
    (miss : ∃ p : FreeUltra, ∀ i, p ∉ F i) :
    pseudoIntersectionNumber ≤ #ι := by
  obtain ⟨p,hp⟩ := miss
  choose B mem avoid using fun i =>
    local_basis (closed i).isOpen_compl (show p ∈ (F i)ᶜ from hp i)
  have all : ∀ a ∈ range B, a ∈ p.val := by
    rintro _ ⟨i,rfl⟩
    exact mem i
  have witness : PseudoWitness (range B) := by
    constructor
    · intro G sub fin _
      apply infinite (p := p)
      exact (Filter.biInter_mem fin).mpr fun a ha => all a (sub ha)
    rintro ⟨s,inf,almost⟩
    obtain ⟨i,t,sub,ht,inside⟩ := pick s inf
    obtain ⟨q,hq⟩ := nonempty_iff.mpr ht
    have hs : q ∈ shadow s := shadow_subset.mpr (almostSubset_of_subset sub) hq
    have hb : q ∈ shadow (B i) := shadow_subset.mpr (almost _ (mem_range_self i)) hs
    exact avoid i hb (inside hq)
  exact (minimumSize_le witness).trans mk_range_le

theorem selection_cover_of_lt_pseudoIntersectionNumber
    (closed : ∀ i, IsClosed (F i))
    (pick : ∀ s : Set ℕ, s.Infinite → ∃ i, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ F i)
    (small : #ι < pseudoIntersectionNumber) :
    (⋃ i, F i) = Set.univ := by
  apply eq_univ_of_forall
  intro p
  by_contra miss
  exact small.not_ge (pseudoIntersectionNumber_le_of_missed_point closed pick
    ⟨p,fun i hi => miss (mem_iUnion.mpr ⟨i,hi⟩)⟩)

/-- Take the shadows of countably many pairwise disjoint infinite columns
and the closed remainder outside their union. Every column is indispensable. -/
theorem countable_closed_selection_no_finite_subcover :
    ∃ F : ℕ → Set FreeUltra, (∀ i, IsClosed (F i)) ∧
      (∀ s : Set ℕ, s.Infinite → ∃ i, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ F i) ∧
      (⋃ i, F i) = Set.univ ∧
      ∀ I : Set ℕ, I.Finite → ∃ p : FreeUltra, ∀ i ∈ I, p ∉ F i := by
  let A (k : ℕ) := range (Nat.pair k)
  let G : ℕ → Set FreeUltra := fun
    | 0 => (⋃ k, shadow (A k))ᶜ
    | k+1 => shadow (A k)
  have closed : ∀ i, IsClosed (G i) := by
    rintro (_|k)
    · exact (isOpen_iUnion fun k => (clopen (A k)).2).isClosed_compl
    exact (clopen (A k)).1
  have pick : ∀ s : Set ℕ, s.Infinite → ∃ i, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ G i := by
    intro s inf
    by_cases hit : ∃ k, (s ∩ A k).Infinite
    · obtain ⟨k,hk⟩ := hit
      exact ⟨k+1,s ∩ A k,inter_subset_left,hk,
        shadow_subset.mpr (almostSubset_of_subset inter_subset_right)⟩
    refine ⟨0,s,Subset.rfl,inf,?_⟩
    intro p hp
    change p ∉ ⋃ k, shadow (A k)
    intro mem
    obtain ⟨k,hk⟩ := mem_iUnion.mp mem
    exact hit ⟨k,infinite (p := p) (A := s ∩ A k) ((p.val : Filter ℕ).inter_sets hp hk)⟩
  refine ⟨G,closed,pick,selection_cover_of_lt_pseudoIntersectionNumber closed pick
    ((mk_nat.trans_lt aleph0_lt_aleph_one).trans_le pseudo_bounds.1),?_⟩
  intro I fin
  obtain ⟨b,hb⟩ := fin.bddAbove
  have inf : (A b).Infinite :=
    infinite_range_of_injective (f := Nat.pair b) fun _ _ h => (Nat.pair_eq_pair.mp h).2
  obtain ⟨p,hp⟩ := nonempty_iff.mpr inf
  refine ⟨p,?_⟩
  rintro (_|k) hi mem
  · exact mem (mem_iUnion.mpr ⟨b,hp⟩)
  have both : (A b ∩ A k).Infinite :=
    infinite (p := p) (A := A b ∩ A k) ((p.val : Filter ℕ).inter_sets hp mem)
  obtain ⟨_,⟨_,rfl⟩,_,eq⟩ := both.nonempty
  exact (Nat.lt_of_succ_le (hb hi)).ne (Nat.pair_eq_pair.mp eq).1

end InfinitaryCombinatorics.FreeUltra
