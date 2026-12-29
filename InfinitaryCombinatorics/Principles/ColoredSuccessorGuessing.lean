import InfinitaryCombinatorics.Principles.StationaryColors
import InfinitaryCombinatorics.Principles.SuccessorGuessingIdeal

/-!
# One coloring of successor positions for all club targets

A family of fewer than cf(X) candidates suffices if it splits every
stationary set of indices. A single candidate then works for the
original sequence on every club. For each target the rows succeeding
in all colors together are positive for the original guessing ideal.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal SetIdeal
universe u
variable {X K I : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder K] [SuccOrder K] {S : Set X}

/-- The same row hits E stationarily often in every color. -/
def ColoredSuccessorHits (f : K → X) (c : K → I) (E : Set X) : Prop :=
  ∀ i, Stationary {j | f (Order.succ j) ∈ E ∧ c j = i}

namespace GuessesSuccessors

theorem common_colors {f : X → K → X} (guess : GuessesSuccessors S f)
    (hc : Order.cof X ≠ ℵ₀) {C : Set (K → I)} (small : #C < Order.cof X)
    (split : ∀ T : Set K, Stationary T → ∃ c ∈ C, ∀ i, Stationary {j ∈ T | c j = i}) :
    ∃ c ∈ C, ∀ E, IsClub E →
      Positive (successorGuessIdeal hc S f) {δ ∈ S | ColoredSuccessorHits (f δ) c E} ∧
      Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  classical
  have main : ∃ c ∈ C, ∀ E, IsClub E →
      Positive (successorGuessIdeal hc S f) {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
    by_contra bad
    have miss (c : C) : ∃ E : Set X, IsClub E ∧ ∀ δ ∈ S, SuccessorHits (f δ) E →
        ¬ ColoredSuccessorHits (f δ) c.val E := by
      by_contra none
      apply bad
      refine ⟨c.val,c.property,?_⟩
      intro E hE sm
      obtain ⟨D,hD,avoid⟩ := sm
      apply none
      refine ⟨E ∩ D,hE.inter hc hD,?_⟩
      intro δ hδ hit colors
      apply avoid δ hδ (SuccessorHits.mono hit inter_subset_right)
      exact ⟨hδ,fun i => (colors i).mono fun _ h => ⟨h.1.1,h.2⟩⟩
    choose E hE avoid using miss
    let F := ⋂ c, E c
    have hF : IsClub F := IsClub.iInter hc (Cardinal.lift_lt.mpr small) hE
    obtain ⟨δ,⟨hδ,hit⟩,_⟩ := guess.guesses F hF F hF
    obtain ⟨c,mem,colors⟩ := split {j | f δ (Order.succ j) ∈ F} hit
    let p : C := ⟨c,mem⟩
    have sub : F ⊆ E p := iInter_subset E p
    apply avoid p δ hδ (SuccessorHits.mono hit sub)
    exact fun i => (colors i).mono fun _ h => ⟨sub h.1,h.2⟩
  obtain ⟨c,mem,ok⟩ := main
  refine ⟨c,mem,fun E hE => ⟨ok E hE,?_⟩⟩
  exact ((successorGuessIdeal.positive_iff_stationary hc guess.rows).mp
    (ok E hE) E hE).mono (fun _ h => h.1.2)

/-- At successor length the Ulam matrix supplies the candidates.
The sequence of club enumerations is unchanged. -/
theorem successor_colors {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    {f : X → Point (Order.succ ν) → X} (guess : GuessesSuccessors S f)
    (hc : Order.cof X ≠ ℵ₀) (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν)
    (small : (Order.succ ν) ^ #I < Order.cof X) :
    ∃ c : Point (Order.succ ν) → I, ∀ E, IsClub E →
      Positive (successorGuessIdeal hc S f) {δ ∈ S | ColoredSuccessorHits (f δ) c E} ∧
      Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have size : #(Point (Order.succ ν)) = Order.succ ν := mk_ord_toType _
  obtain ⟨C,bound,split⟩ := stationary_successor_colors (X := Point (Order.succ ν))
    hν (type_toType _) I (hi.trans_eq size.symm)
  rw [size] at bound
  obtain ⟨c,_,ok⟩ := guess.common_colors hc (bound.trans_lt small) split
  exact ⟨c,ok⟩

end GuessesSuccessors

/-- For κ = ν⁺, the bound κ ^ #I < τ gives one sequence and one
coloring working simultaneously for every target club in τ. -/
theorem shelah_colored_successor_guessing {ν τ : Cardinal.{u}} (hν : ℵ₀ ≤ ν)
    (ht : τ.IsRegular) (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν)
    (small : (Order.succ ν) ^ #I < τ) {S : Set (Point τ)}
    (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ∀ i, Stationary {j | f δ (Order.succ j) ∈ E ∧ c j = i}} := by
  have one : 1 ≤ #I := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr inferInstance)
  have gap := (self_le_power (Order.succ ν) one).trans_lt small
  have hu := hν.trans_lt (Order.lt_succ ν)
  have cf : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  have hc := ((hu.trans gap).trans_eq cf.symm).ne'
  obtain ⟨f,guess⟩ := shelah_weak_club_guessing (isRegular_succ hν) hu ht gap hs hS
  obtain ⟨c,ok⟩ := guess.successor_colors hν hc I hi (small.trans_eq cf.symm)
  exact ⟨f,c,guess,fun E hE => (ok E hE).2⟩

end InfinitaryCombinatorics
