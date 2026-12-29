import InfinitaryCombinatorics.Principles.CountableSuccessorGuessing
import InfinitaryCombinatorics.PCF.MeetingThrough
import InfinitaryCombinatorics.PCF.ShelahGuessingCover

/-!
# A stationary pseudopower obstruction to countably colored club guessing

For rows of length ν⁺ it suffices to test singular cardinals through ν.
The ambient regular cardinal τ may be the immediate successor of ν⁺.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF Invariants Ordinal
universe u
variable {ν τ : Cardinal.{u}}

/-- A successor bound adds no singular cardinal to the test. -/
theorem PCF.QuietThrough.succ (h : QuietThrough ν) : QuietThrough (Order.succ ν) := by
  intro L low sing
  exact h L (le_of_not_gt fun gt => (sing.isSuccLimit.succ_lt gt).not_ge low) sing

/-- Local nonstationarity suffices for a single coloring working for every club. -/
theorem PCF.QuietThrough.countable_colors (h : QuietThrough ν)
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have le : ℵ₁ ≤ Order.succ ν := by rw [← succ_aleph0]; exact Order.succ_le_succ hn
  exact countable_successor_guessing hn ht gap (h.succ.meeting le le_rfl) bound I hs hS

/-- The countable meeting family supplied by the Strong Hypothesis also
gives the uniform coloring at every regular τ above the row length. -/
theorem PCF.ShelahStrong.countable_colors (h : ShelahStrong.{u})
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have le : ℵ₁ ≤ Order.succ ν := by rw [← succ_aleph0]; exact Order.succ_le_succ hn
  exact countable_successor_guessing hn ht gap (h.meeting le) bound I hs hS

/-- Failure on one stationary set forces a stationary set of singulars of
countable cofinality with pseudopower above a common singular bound L. -/
theorem stationary_high_of_no_countable_colors
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν))
    (fail : ¬ ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E}) :
    ∃ L ≤ ν, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) := by
  by_contra! h
  exact fail (PCF.QuietThrough.countable_colors h hn ht gap bound I hs hS)

end InfinitaryCombinatorics
