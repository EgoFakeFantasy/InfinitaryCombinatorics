import InfinitaryCombinatorics.Principles.SmallStationaryPalettes
import InfinitaryCombinatorics.Principles.SimultaneousColors

/-!
# Uniform successor colors from small palettes

The bounds are tested against the ambient cofinality. Countable colors
need only the bound on a palette on the naturals. For an infinite
regular number λ of colors one can instead use the bound on 2 ^ λ.
The chosen row enumerations stay fixed through the coloring step.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF Invariants SetIdeal
universe u
variable {ν τ : Cardinal.{u}} {I : Type u} [Nonempty I]

/-- Either bound gives one coloring for the given sequence, uniformly
over clubs and independently of the row. -/
theorem GuessesSuccessors.colors_of_small_palette
    {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {S : Set X} {f : X → Point (Order.succ ν) → X}
    (guess : GuessesSuccessors S f) (hn : ℵ₀ ≤ ν) (gap : Order.succ ν < Order.cof X)
    (palette :
      (Countable I ∧
        Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) < Order.cof X) ∨
      ((#I).IsRegular ∧ #I ≤ Order.succ ν ∧ 2 ^ #I < Order.cof X)) :
    let hc := ((hn.trans_lt (Order.lt_succ ν)).trans gap).ne'
    ∃ c : Point (Order.succ ν) → I, ∀ E, IsClub E →
      Positive (successorGuessIdeal hc S f) {δ ∈ S | ColoredSuccessorHits (f δ) c E} ∧
      Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  intro hc
  have candidates : ∃ C : Set (Point (Order.succ ν) → I), #C < Order.cof X ∧
      ∀ T : Set (Point (Order.succ ν)), Stationary T →
        ∃ c ∈ C, ∀ i, Stationary {x ∈ T | c x = i} := by
    rcases palette with ⟨cnt,small⟩ | ⟨reg,le,small⟩
    · let := cnt
      obtain ⟨C,size,hit⟩ := stationary_countable_colors_of_bound hn
        (le_max_left _ _) (le_max_right _ _) I
      exact ⟨C,size.trans_lt (max_lt gap small),hit⟩
    obtain ⟨C,size,hit⟩ := stationary_regular_colors_of_bound hn
      (le_max_left _ _) reg le (le_max_right _ _)
    exact ⟨C,size.trans_lt (max_lt gap small),hit⟩
  obtain ⟨C,size,split⟩ := candidates
  obtain ⟨c,_,ok⟩ := guess.common_colors hc size split
  exact ⟨c,ok⟩

/-- The same labelling splits every late column. Inside every resulting
cell, each diagonal test succeeds positively with a common cutoff
across all colors for each earlier club. -/
theorem coloredGuessIdeal.tail_diagonal
    {K : Type u} [LinearOrder K] [SuccOrder K] [WellFoundedLT K]
    {S : Set (Point τ)} {f : Point τ → K → Point τ} {c : K → I}
    (hc : Order.cof (Point τ) ≠ ℵ₀) (ht : τ.IsRegular) (hk : Order.cof K ≠ ℵ₀)
    (short : #K < τ) (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
    (proper : (coloredGuessIdeal hc S f c).IsProper) :
    ∃ (label : Point τ → Point τ) (start : K), (∀ b, label b ≤ b) ∧
      ∀ k ≥ start,
        let p := fun a => {δ ∈ S | label (f δ k) = a}
        FixedColorPartition hc S S p f c ∧
        ∀ E : Point τ → Set (Point τ), (∀ x, IsClub (E x)) → ∀ a,
          Positive (coloredGuessIdeal hc S f c) {δ ∈ p a |
            ∃ D : I → Set K, (∀ i, Stationary (D i) ∧ ∀ j ∈ D i, c j = i) ∧
            ∀ x < δ, ∃ j, ∀ i, ∀ m ∈ D i, j ≤ m → f δ (Order.succ m) ∈ E x} := by
  have pos : Positive (coloredGuessIdeal hc S f c) S := by
    apply (coloredGuessIdeal.positive_iff_stationary hc rows).mpr
    simpa only [inter_self] using (coloredGuessIdeal.proper_iff hc rows).mp proper
  obtain ⟨label,low,all⟩ := coloredGuessIdeal.simultaneous hc ht hk short rows
    (T := fun _ : Point τ => S) (mk_ord_toType _).le (fun _ => Subset.rfl) (fun _ => pos)
  obtain ⟨start,tail⟩ := all (Classical.choice (point_nonempty ht))
  refine ⟨label,start,low,fun k h => ⟨tail k h,?_⟩⟩
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) := by
    simpa using PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x
  intro E hE a bad
  exact coloredGuessIdeal.diagonal_hits hc rows small ((tail k h).positive.1 a) E hE
    ((coloredGuessIdeal hc S f c).subset_small bad fun _ m => ⟨m.1.2,m.2⟩)

/-- At the immediate successor, countably many colors require no local
meeting hypothesis. The conclusion also applies at larger regular
cardinals when the palette is strictly smaller than the ambient space. -/
theorem shelah_small_palette_guessing
    (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular) (gap : Order.succ ν < τ)
    (I : Type u) [Nonempty I]
    (palette :
      (Countable I ∧ Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) < τ) ∨
      ((#I).IsRegular ∧ #I ≤ Order.succ ν ∧ 2 ^ #I < τ))
    {S : Set (Point τ)} (hs : Stationary S) (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I),
      GuessesSuccessors S f ∧ (coloredGuessIdeal hc S f c).IsProper ∧
      (coloredGuessIdeal hc S f c).Normal ∧
      ∀ E, IsClub E → Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} := by
  intro hc
  have hu := hn.trans_lt (Order.lt_succ ν)
  have cf : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  obtain ⟨f,guess⟩ := shelah_weak_club_guessing (isRegular_succ hn) hu ht gap hs hS
  obtain ⟨c,all⟩ := guess.colors_of_small_palette (I := I) hn (gap.trans_eq cf.symm)
    (by rw [cf]; exact palette)
  have hk := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt (isRegular_succ hn) hu
  have hit (E) (hE : IsClub E) := (all E hE).2
  exact ⟨f,c,guess,(coloredGuessIdeal.proper_iff hc guess.rows).mpr hit,
    (coloredGuessIdeal.normal_bounded hc ht hk guess.rows (c := c)).1,hit⟩

end InfinitaryCombinatorics
