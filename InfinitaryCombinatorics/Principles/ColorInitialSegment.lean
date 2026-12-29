import InfinitaryCombinatorics.Principles.SuccessorColorObstruction
import InfinitaryCombinatorics.Principles.ColoredGuessIdeal
import InfinitaryCombinatorics.PCF.LocalGuessingObstruction

/-! # A normal ideal for simultaneous countable color guessing -/

namespace InfinitaryCombinatorics
open Set Cardinal PCF Invariants Ordinal SetIdeal
universe u
variable {ν τ : Cardinal.{u}}

/-- On each successful row one stationary set per color works for all
earlier clubs. The cutoff for an earlier club works for all colors. -/
theorem PCF.QuietThrough.diagonal_colors (h : QuietThrough ν)
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      let J := coloredGuessIdeal hc S f c
      GuessesSuccessors S f ∧ J.IsProper ∧ J.Normal ∧
      ∀ T, Positive J T → ∀ E : Point τ → Set (Point τ), (∀ x, IsClub (E x)) →
        Positive J {δ ∈ S ∩ T |
          ∃ D : I → Set (Point (Order.succ ν)), (∀ i, Stationary (D i) ∧ ∀ k ∈ D i, c k = i) ∧
          ∀ x < δ, ∃ j, ∀ i, ∀ k ∈ D i, j ≤ k → f δ (Order.succ k) ∈ E x} := by
  intro hc
  obtain ⟨f,c,guess,hit⟩ := h.countable_colors hn ht gap bound I hs hS
  have hk := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt
    (isRegular_succ hn) (hn.trans_lt (Order.lt_succ ν))
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) := by
    simpa using PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x
  exact ⟨f,c,guess,(coloredGuessIdeal.proper_iff hc guess.rows).mpr hit,
    coloredGuessIdeal.normal hc guess.rows hk small,
    fun _ => coloredGuessIdeal.diagonal_hits hc guess.rows small⟩

theorem countable_colors_of_lt_aleph_omega_one (small : ν < ℵ_ ((ℵ₁ : Cardinal.{u}).ord))
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} :=
  (quietThrough_of_lt_aleph_omega_one small).countable_colors hn ht gap bound I hs hS

end InfinitaryCombinatorics
