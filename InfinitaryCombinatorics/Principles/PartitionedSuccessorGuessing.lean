import InfinitaryCombinatorics.Principles.SuccessorGuessingIdeal

/-!
# One successor-hit sequence for a stationary partition

Every prescribed stationary partition admits one fixed family of
enumerations. Its failure ideal has disjoint positive sets indexed by
the whole ambient order, already at the direct successor.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal
universe u
variable {X K : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [WellFoundedLT K] {κ τ : Cardinal.{u}} {δ : X}

open SetIdeal
variable [SuccOrder K] {S : Set X} {p : X → Set X} {f : X → K → X}

omit [WellFoundedLT X] [WellFoundedLT K] in
theorem StationaryPartition.combine_successor_hits [Nonempty X] (hp : StationaryPartition S p)
    (hg : ∀ i, ∃ r : X → K → X, GuessesSuccessors (p i) r) :
    ∃ g : X → K → X, GuessesSuccessors S g ∧ ∀ i, GuessesSuccessors (p i) g := by
  classical
  choose F hF using hg
  have belongs (δ) (hδ : δ ∈ S) : ∃ i, δ ∈ p i := mem_iUnion.mp (hp.2.2.symm ▸ hδ)
  choose! colour hc using belongs
  let g (δ) := F (colour δ) δ
  have rows (δ) (hδ : δ ∈ S) : ClubEnumeration δ (g δ) :=
    (hF (colour δ)).rows δ (hc δ hδ)
  have cells (i) : GuessesSuccessors (p i) g := by
    refine ⟨fun δ hδ => rows δ (hp.cell_subset _ hδ),fun E hE => ?_⟩
    apply ((hF i).guesses E hE).mono
    rintro δ ⟨hδ,hit⟩
    have eq : colour δ = i := by
      by_contra ne
      exact disjoint_left.mp (hp.2.1 ne) (hc δ (hp.cell_subset i hδ)) hδ
    exact ⟨hδ,by simpa only [g,eq] using hit⟩
  obtain ⟨i⟩ := ‹Nonempty X›
  exact ⟨g,⟨rows,fun E hE => ((cells i).guesses E hE).mono
    fun _ h => ⟨hp.cell_subset i h.1,h.2⟩⟩,cells⟩

theorem shelah_partitioned_successor_guessing (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : τ.IsRegular) (lt : κ < τ) {S : Set (Point τ)}
    (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) κ) :
    ∃ (p : Point τ → Set (Point τ)) (f : Point τ → Point κ → Point τ),
      StationaryPartition S p ∧ GuessesSuccessors S f ∧ ∀ i, GuessesSuccessors (p i) f := by
  have : Nonempty (Point τ) := point_nonempty ht
  obtain ⟨p,hp⟩ := Stationary.split_bounded_cofinality hu.le ht lt hs (fun _ h => (hS h).2.le)
  obtain ⟨f,guess,cells⟩ := hp.combine_successor_hits fun i =>
    shelah_weak_club_guessing hk hu ht lt (hp.1 i) ((hp.cell_subset i).trans hS)
  exact ⟨p,f,hp,guess,cells⟩

namespace GuessesSuccessors
omit [WellFoundedLT K] in
theorem cell_positive (guess : GuessesSuccessors S f) (hc : Order.cof X ≠ ℵ₀)
    {T : Set X} (sub : T ⊆ S) (hit : GuessesSuccessors T f) :
    Positive (successorGuessIdeal hc S f) T := by
  apply (successorGuessIdeal.positive_iff_stationary hc guess.rows).mpr
  intro E hE
  exact (hit.guesses E hE).mono (fun _ h => ⟨⟨sub h.1,h.1⟩,h.2⟩)

omit [WellFoundedLT K] in
theorem partition_size (guess : GuessesSuccessors S f) (hc : Order.cof X ≠ ℵ₀)
    (hp : StationaryPartition S p) (hits : ∀ i, GuessesSuccessors (p i) f) :
    #(Filter.Germ (dual (successorGuessIdeal hc S f)) Prop) = 2 ^ #X ∧
    ¬ Saturated (successorGuessIdeal hc S f) #X := by
  have pos (i) := guess.cell_positive hc (hp.cell_subset i) (hits i)
  exact ⟨quotient_card_of_disjoint pos hp.2.1,fun h =>
    (lt_irrefl #X) (h p (antichainMod_of_disjoint pos hp.2.1))⟩

theorem intersections {g : X → Point κ → X} (guess : GuessesSuccessors S g) :
    S.Pairwise (fun a b => #(range (g a) ∩ range (g b) : Set X) < κ) := by
  intro a ha b hb ne
  rcases lt_or_gt_of_ne ne with l|l
  · exact (guess.rows a ha).club.inter_small (guess.rows b hb).club (guess.rows b hb).order_type l
  rw [inter_comm]
  exact (guess.rows b hb).club.inter_small (guess.rows a ha).club (guess.rows a ha).order_type l

end GuessesSuccessors
end InfinitaryCombinatorics
