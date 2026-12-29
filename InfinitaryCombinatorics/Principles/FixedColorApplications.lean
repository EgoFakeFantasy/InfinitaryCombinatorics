import InfinitaryCombinatorics.Principles.FixedColorSplitting
import InfinitaryCombinatorics.Principles.ColorInitialSegment

/-!
# Fixed color partitions at successor row length

Choose a single coloring on the original domain. A common coordinate
then distinguishes the cells for every future target, including the
initial segments of a sequence of clubs in the countable color case.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF Invariants Ordinal SetIdeal
universe u
variable {ν τ : Cardinal.{u}}

/-- Under the usual power bound, the coloring is independent of the cell. -/
theorem shelah_fixed_color_partition (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν) (small : (Order.succ ν) ^ #I < τ)
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    let one : 1 ≤ #I := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr inferInstance)
    let gap := (self_le_power (Order.succ ν) one).trans_lt small
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I)
      (k : Point (Order.succ ν)) (label : Point τ → Point τ),
      GuessesSuccessors S f ∧
      FixedColorPartition hc S S (fun i => {δ ∈ S | label (f δ k) = i}) f c := by
  intro one gap hc
  have hu := hn.trans_lt (Order.lt_succ ν)
  have hk := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt (isRegular_succ hn) hu
  obtain ⟨f,c,guess,hit⟩ := shelah_colored_successor_guessing hn ht I hi small hs hS
  have proper : (coloredGuessIdeal hc S f c).IsProper :=
    (coloredGuessIdeal.proper_iff hc guess.rows).mpr hit
  obtain ⟨k,label,part⟩ := coloredGuessIdeal.split_of_proper hc ht hk
    ((mk_ord_toType _).trans_lt gap) guess.rows proper
  exact ⟨f,c,k,label,guess,part⟩

/-- In every cell, positively many rows simultaneously handle all earlier
targets, with a common cutoff across colors for each earlier target. -/
theorem PCF.QuietThrough.partitioned_diagonal_colors (h : QuietThrough ν)
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (SetIdeal.uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I)
      (k : Point (Order.succ ν)) (label : Point τ → Point τ),
      let J := coloredGuessIdeal hc S f c
      let p := fun i => {δ ∈ S | label (f δ k) = i}
      GuessesSuccessors S f ∧ J.IsProper ∧ J.Normal ∧ FixedColorPartition hc S S p f c ∧
      ∀ E : Point τ → Set (Point τ), (∀ x, IsClub (E x)) → ∀ a,
        Positive J {δ ∈ p a |
          ∃ D : I → Set (Point (Order.succ ν)), (∀ i, Stationary (D i) ∧ ∀ k ∈ D i, c k = i) ∧
          ∀ x < δ, ∃ j, ∀ i, ∀ k ∈ D i, j ≤ k → f δ (Order.succ k) ∈ E x} := by
  intro hc
  obtain ⟨f,c,guess,proper,normal,diag⟩ := h.diagonal_colors hn ht gap bound I hs hS
  have hk := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt
    (isRegular_succ hn) (hn.trans_lt (Order.lt_succ ν))
  obtain ⟨k,label,part⟩ := coloredGuessIdeal.split_of_proper hc ht hk
    ((mk_ord_toType _).trans_lt gap) guess.rows proper
  refine ⟨f,c,k,label,guess,proper,normal,part,?_⟩
  intro E hE a small
  exact diag _ (part.positive.1 a) E hE
    ((coloredGuessIdeal hc S f c).subset_small small fun _ m => ⟨m.1.2,m.2⟩)

end InfinitaryCombinatorics
