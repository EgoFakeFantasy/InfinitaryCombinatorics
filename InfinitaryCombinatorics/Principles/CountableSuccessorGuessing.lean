import InfinitaryCombinatorics.Invariants.CountableColors
import InfinitaryCombinatorics.Principles.MeetingColors
import InfinitaryCombinatorics.Principles.StationaryPalettes
import InfinitaryCombinatorics.Principles.ColoredSuccessorGuessing

/-!
# Countable palettes for successor club guessing

Uniformize the Ulam row and a coloring of its columns at the same time.
Instead of listing all countable choices of columns, use a small meeting
family and a family of colorings of the naturals. Either a dominating
or a nonmeagre family supplies the latter.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal Invariants Ordinal
universe u

/-- A cardinal bound on either of the two countable palettes suffices. -/
theorem countable_palette_of_bound {κ : Cardinal.{u}}
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) ≤ κ) :
    ∃ D : Set (ℕ → ℕ), Cardinal.lift.{u} #D ≤ κ ∧
      ∀ S : Set ℕ, S.Infinite → ∃ c ∈ D, ∀ i : ℕ, {j ∈ S | c j = i}.Infinite := by
  rw [Cardinal.lift_min] at bound
  rcases min_le_iff.mp bound with h | h
  · obtain ⟨D,small,works⟩ := countable_palette_dominating
    exact ⟨D,(Cardinal.lift_le.mpr small).trans h,works⟩
  obtain ⟨D,small,works⟩ := countable_palette_non_category
  exact ⟨D,(Cardinal.lift_le.mpr small).trans h,works⟩

variable {ν τ : Cardinal.{u}}

theorem stationary_countable_palettes (hn : ℵ₀ ≤ ν)
    (meet : ShelahGuessing.H ℵ₁ (Order.succ ν))
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I] :
    ∃ C : Set (Point (Order.succ ν) → I), #C ≤ Order.succ ν ∧
      ∀ s : Set (Point (Order.succ ν)), Stationary s →
        ∃ c ∈ C, ∀ i, Stationary {x ∈ s | c x = i} := by
  obtain ⟨D,ds,works⟩ := countable_palette_of_bound bound
  have size : #(Point (Order.succ ν)) = Order.succ ν := mk_ord_toType _
  have le : ℵ₁ ≤ Order.succ ν := by rw [← succ_aleph0]; exact Order.succ_le_succ hn
  obtain ⟨F,hF,good⟩ := meet.countable_colors (hn.trans (Order.lt_succ ν).le)
    size.le ds works
  obtain ⟨read,surj⟩ := exists_surjective_nat I
  let P : Set (Point (Order.succ ν) → I) := (fun c => read ∘ c) '' F
  have small : #P ≤ #(Point (Order.succ ν)) := mk_image_le.trans (hF.trans_eq size.symm)
  have hits : ∀ s : Set (Point (Order.succ ν)), #s = #(Point (Order.succ ν)) →
      ∃ c ∈ P, ∀ i, ∃ x ∈ s, c x = i := by
    intro s hs
    obtain ⟨c,hc,all⟩ := good s (le.trans_eq (hs.trans size).symm)
    refine ⟨read ∘ c,⟨c,hc,rfl⟩,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := surj i
    obtain ⟨x,hx,eq⟩ := (all j).nonempty
    exact ⟨x,hx,congrArg read eq⟩
  obtain ⟨C,hc,split⟩ := stationary_color_transfer hn (type_toType _) small hits
  exact ⟨C,hc.trans_eq size,split⟩

/-- The given enumeration is kept, and one coloring of its index
order works for all clubs. The successful rows form a positive set
for the original guessing ideal. -/
theorem GuessesSuccessors.countable_colors {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} {f : X → Point (Order.succ ν) → X} (guess : GuessesSuccessors S f)
    (hn : ℵ₀ ≤ ν) (gap : Order.succ ν < Order.cof X)
    (meet : ShelahGuessing.H ℵ₁ (Order.succ ν))
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I] :
    let hc := ((hn.trans_lt (Order.lt_succ ν)).trans gap).ne'
    ∃ c : Point (Order.succ ν) → I, ∀ E, IsClub E →
      Positive (successorGuessIdeal hc S f) {δ ∈ S | ColoredSuccessorHits (f δ) c E} ∧
      Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  intro hc
  obtain ⟨C,le,split⟩ := stationary_countable_palettes hn meet bound I
  obtain ⟨c,_,ok⟩ := guess.common_colors hc (le.trans_lt gap) split
  exact ⟨c,ok⟩

/-- Countably many colors even at the direct successor. No exponentiation
bound on the row length occurs in the hypothesis. -/
theorem countable_successor_guessing (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (gap : Order.succ ν < τ) (meet : ShelahGuessing.H ℵ₁ (Order.succ ν))
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) ≤ Order.succ ν)
    (I : Type u) [Nonempty I] [Countable I]
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  have hu := hn.trans_lt (Order.lt_succ ν)
  have cf : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  obtain ⟨f,guess⟩ := shelah_weak_club_guessing (isRegular_succ hn) hu ht gap hs hS
  obtain ⟨c,ok⟩ := guess.countable_colors hn (gap.trans_eq cf.symm) meet bound I
  exact ⟨f,c,guess,fun E hE => (ok E hE).2⟩

end InfinitaryCombinatorics
