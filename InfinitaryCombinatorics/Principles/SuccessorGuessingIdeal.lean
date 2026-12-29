import InfinitaryCombinatorics.Principles.WeakClubGuessing

/-!
# The ideal associated to successor hits

A set of rows is small when one club misses the successor-hit test
on all of them. The test is invariant under deleting a bounded set of
indices. This gives normality by diagonal intersection. The same row
enumerations also allow a comparison with tail guessing.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

open SetIdeal
variable [SuccOrder K]

omit [LinearOrder X] [WellFoundedLT X] [WellFoundedLT K] in
theorem successorRow_mono (f : X → K → X) (δ : X) :
    Monotone (SuccessorHits (f δ)) := fun _ _ sub hit => hit.mono sub

def successorGuessIdeal (hc : Order.cof X ≠ ℵ₀) (S : Set X) (f : X → K → X) :
    SetIdeal X :=
  clubTestIdeal hc S (successorRow_mono f)

namespace successorGuessIdeal
variable (hc : Order.cof X ≠ ℵ₀) {S T : Set X} {f : X → K → X}

omit [WellFoundedLT K] in
theorem complete (S : Set X) (f : X → K → X) :
    CompleteBelow (successorGuessIdeal hc S f) (Order.cof X) :=
  clubTestIdeal.complete hc (successorRow_mono f) S

omit [WellFoundedLT K] in
theorem localize (S T : Set X) (f : X → K → X) :
    (successorGuessIdeal hc S f).localize (· ∈ T) = successorGuessIdeal hc (S ∩ T) f :=
  clubTestIdeal.localize hc (successorRow_mono f) S T

variable (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
include rows

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem closed_target :
    ∀ δ ∈ S, ∀ E, IsClub E → SuccessorHits (f δ) E → δ ∈ E :=
  fun δ hδ _ hE hit =>
    PcfProject.strictLimitPoints_subset_of_dirSupClosed hE.dirSupClosed
      ((rows δ hδ).successor_hit_limit hit)

omit [WellFoundedLT K] in
theorem positive_iff_stationary :
    Positive (successorGuessIdeal hc S f) T ↔
      ∀ E, IsClub E → Stationary {δ ∈ S ∩ T | SuccessorHits (f δ) E} :=
  clubTestIdeal.positive_iff_stationary hc (successorRow_mono f) (closed_target rows)

omit [WellFoundedLT K] in
theorem proper_iff :
    (successorGuessIdeal hc S f).IsProper ↔ GuessesSuccessors S f := by
  rw [successorGuessIdeal,
    clubTestIdeal.proper_iff hc (successorRow_mono f) (closed_target rows)]
  exact ⟨fun h => ⟨rows,h⟩,fun h => h.guesses⟩

omit [WellFoundedLT K] in
theorem contains_nonstationary (ht : PcfProject.Nonstationary T) :
    (successorGuessIdeal hc S f).Small (· ∈ T) :=
  clubTestIdeal.contains_nonstationary hc (successorRow_mono f) (closed_target rows) ht

theorem normal (hk : Order.cof K ≠ ℵ₀) (small : ∀ x : X, #(Iic x) < Order.cof X) :
    SetIdeal.Normal (successorGuessIdeal hc S f) := by
  intro A hA
  change ∀ i, ∃ E, IsClub E ∧ ∀ δ ∈ S, SuccessorHits (f δ) E → δ ∉ A i at hA
  choose E hE avoid using hA
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => Cardinal.lift_lt.mpr (small x))
  refine ⟨_,diag E hE,?_⟩
  rintro δ hδ hit ⟨i,hi,hm⟩
  obtain ⟨j,hj⟩ := (rows δ hδ).above i hi
  apply avoid i δ hδ _ hm
  apply (Stationary.inter_club hit (PcfProject.isClub_Ici j) hk).mono
  intro k h
  have l : j ≤ Order.succ k := (show j ≤ k from h.2).trans (Order.le_succ k)
  exact h.1 i (hj.trans_le ((rows δ hδ).strict.monotone l))

/-- Tail containment gives a club of successful indices. -/
theorem small_tail (hk : Order.cof K ≠ ℵ₀) {A : X → Prop}
    (sm : (successorGuessIdeal hc S f).Small A) :
    (tailGuessIdeal hc S (fun δ => range (f δ))).Small A := by
  obtain ⟨E,hE,avoid⟩ := sm
  refine ⟨E,hE,?_⟩
  rintro δ hδ ⟨a,ha,tail⟩
  obtain ⟨j,hj⟩ := (rows δ hδ).above a ha
  have : Nonempty K := ⟨j⟩
  apply avoid δ hδ
  apply Stationary.mono (PcfProject.isClub_stationary hk (PcfProject.isClub_Ici j))
  intro k hk
  have l : j ≤ Order.succ k := (show j ≤ k from hk).trans (Order.le_succ k)
  exact tail _ (mem_range_self _) (hj.trans_le ((rows δ hδ).strict.monotone l))

omit [WellFoundedLT K] rows in
/-- Restricting to rows successful on any one test club preserves
positivity for the original ideal. -/
theorem positive_successes (ht : Positive (successorGuessIdeal hc S f) T)
    {D : Set X} (hd : IsClub D) :
    Positive (successorGuessIdeal hc S f) {δ ∈ S ∩ T | SuccessorHits (f δ) D} := by
  apply (clubTestIdeal.positive_iff_hits hc (successorRow_mono f)).mpr
  intro E he
  obtain ⟨δ,hm,hit⟩ :=
    (clubTestIdeal.positive_iff_hits hc (successorRow_mono f)).mp ht _ (hd.inter hc he)
  exact ⟨δ,⟨hm.1,hm,SuccessorHits.mono hit inter_subset_left⟩,
    SuccessorHits.mono hit inter_subset_right⟩

omit [WellFoundedLT K] in
/-- For a sequence of clubs indexed by the full ambient order there
are positively many rows with one stationary index set. On that set
the row eventually meets every target indexed below its endpoint. -/
theorem diagonal_hits (small : ∀ x : X, #(Iic x) < Order.cof X)
    (ht : Positive (successorGuessIdeal hc S f) T)
    (E : X → Set X) (hE : ∀ i, IsClub (E i)) :
    Positive (successorGuessIdeal hc S f)
      {δ ∈ S ∩ T | ∃ D : Set K, Stationary D ∧
        ∀ i < δ, ∃ j, ∀ k ∈ D, j ≤ k → f δ (Order.succ k) ∈ E i} := by
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => Cardinal.lift_lt.mpr (small x))
  apply mt ((successorGuessIdeal hc S f).subset_small · ?_) (positive_successes hc ht (diag E hE))
  rintro δ ⟨hm,hit⟩
  refine ⟨hm,_,hit,fun i hi => ?_⟩
  obtain ⟨j,hj⟩ := (rows δ hm.1).above i hi
  refine ⟨j,fun k h hk => ?_⟩
  exact h i (hj.trans_le ((rows δ hm.1).strict.monotone (hk.trans (Order.le_succ k))))

/-- A fixed point can be imposed on a positive subfamily. Full-row
guessing fails on that subfamily, even with the same enumerations. -/
theorem separate_full [NoMaxOrder X] (hk : Order.cof K ≠ ℵ₀)
    (small : ∀ x : X, #(Iic x) < Order.cof X)
    (ht : Positive (successorGuessIdeal hc S f) T) :
    ∃ x, Positive (successorGuessIdeal hc S f) {δ ∈ T | x ∈ range (f δ)} ∧
      (clubGuessIdeal hc S (fun δ => range (f δ))).Small
        (fun δ => δ ∈ T ∧ x ∈ range (f δ)) := by
  by_contra bad
  have sm (x : X) : (successorGuessIdeal hc S f).Small
      (fun δ => δ ∈ T ∧ x ∈ range (f δ)) :=
    of_not_not fun hp => bad ⟨x,hp,(clubGuessIdeal hc S (fun δ => range (f δ))).subset_small
      (clubGuessIdeal.incidence_small hc S _ x) (fun _ h => h.2)⟩
  obtain ⟨E,hE,avoid⟩ := normal hc rows hk small (fun x => {δ ∈ T | x ∈ range (f δ)}) sm
  obtain ⟨δ,⟨hδ,ht'⟩,hit⟩ := (clubTestIdeal.positive_iff_hits hc
    (successorRow_mono f)).mp ht E hE
  obtain ⟨a,ha⟩ := (rows δ hδ).club.2.1.1
  obtain ⟨i,_⟩ := (rows δ hδ).above a ha
  exact avoid δ hδ hit ⟨_,(rows δ hδ).below i,ht',mem_range_self i⟩

end successorGuessIdeal
end InfinitaryCombinatorics
