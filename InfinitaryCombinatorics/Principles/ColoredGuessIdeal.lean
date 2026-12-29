import InfinitaryCombinatorics.Principles.ColoredSuccessorGuessing

/-!
# The guessing ideal for a fixed coloring of successor positions

A single coloring is used on every row. On a diagonal club, the same
stationary set for each color works for all earlier targets. The cutoff
for each target is determined by the row alone, independently of color.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {X K I : Type u} [LinearOrder K] [SuccOrder K]

theorem coloredRow_mono (f : X → K → X) (c : K → I) (δ : X) :
    Monotone (ColoredSuccessorHits (f δ) c) :=
  fun _ _ sub hit i => (hit i).mono fun _ h => ⟨sub h.1,h.2⟩

variable [LinearOrder X] [WellFoundedLT X]

/-- One club must defeat the simultaneous color test on all the selected rows. -/
def coloredGuessIdeal (hc : Order.cof X ≠ ℵ₀) (S : Set X) (f : X → K → X) (c : K → I) :
    SetIdeal X :=
  clubTestIdeal hc S (coloredRow_mono f c)

namespace coloredGuessIdeal
variable (hc : Order.cof X ≠ ℵ₀) {S T : Set X} {f : X → K → X} {c : K → I}

theorem positive_successes (ht : Positive (coloredGuessIdeal hc S f c) T)
    {D : Set X} (hd : IsClub D) :
    Positive (coloredGuessIdeal hc S f c) {δ ∈ S ∩ T | ColoredSuccessorHits (f δ) c D} := by
  apply (clubTestIdeal.positive_iff_hits hc (coloredRow_mono f c)).mpr
  intro E he
  obtain ⟨δ,hm,hit⟩ :=
    (clubTestIdeal.positive_iff_hits hc (coloredRow_mono f c)).mp ht _ (hd.inter hc he)
  exact ⟨δ,⟨hm.1,hm,coloredRow_mono f c δ inter_subset_left hit⟩,
    coloredRow_mono f c δ inter_subset_right hit⟩

variable (rows : ∀ δ ∈ S, ClubEnumeration δ (f δ))
include rows

omit [WellFoundedLT X] in
theorem closed_target [Nonempty I] :
    ∀ δ ∈ S, ∀ E, IsClub E → ColoredSuccessorHits (f δ) c E → δ ∈ E := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro δ hδ E hE hit
  exact successorGuessIdeal.closed_target rows δ hδ E hE ((hit i).mono fun _ h => h.1)

theorem positive_iff_stationary [Nonempty I] :
    Positive (coloredGuessIdeal hc S f c) T ↔
      ∀ E, IsClub E → Stationary {δ ∈ S ∩ T | ColoredSuccessorHits (f δ) c E} :=
  clubTestIdeal.positive_iff_stationary hc (coloredRow_mono f c) (closed_target rows)

theorem proper_iff [Nonempty I] :
    (coloredGuessIdeal hc S f c).IsProper ↔
      ∀ E, IsClub E → Stationary {δ ∈ S | ColoredSuccessorHits (f δ) c E} :=
  clubTestIdeal.proper_iff hc (coloredRow_mono f c) (closed_target rows)

omit [WellFoundedLT X] in
private theorem diagonal_row {δ : X} (hδ : δ ∈ S) {E : X → Set X}
    (hit : ColoredSuccessorHits (f δ) c (PcfProject.DiagonalInter E)) :
    ∃ D : I → Set K, (∀ i, Stationary (D i) ∧ ∀ k ∈ D i, c k = i) ∧
      ∀ x < δ, ∃ j, ∀ i, ∀ k ∈ D i, j ≤ k → f δ (Order.succ k) ∈ E x := by
  refine ⟨fun i => {k | f δ (Order.succ k) ∈ PcfProject.DiagonalInter E ∧ c k = i},
    fun i => ⟨hit i,fun _ h => h.2⟩,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := (rows δ hδ).above x hx
  refine ⟨j,fun _ k h hk => ?_⟩
  exact h.1 x (hj.trans_le ((rows δ hδ).strict.monotone (hk.trans (Order.le_succ k))))

theorem normal [WellFoundedLT K] (hk : Order.cof K ≠ ℵ₀)
    (small : ∀ x : X, #(Iic x) < Order.cof X) :
    SetIdeal.Normal (coloredGuessIdeal hc S f c) := by
  intro A hA
  change ∀ i, ∃ E, IsClub E ∧ ∀ δ ∈ S, ColoredSuccessorHits (f δ) c E → δ ∉ A i at hA
  choose E hE avoid using hA
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => Cardinal.lift_lt.mpr (small x))
  refine ⟨_,diag E hE,?_⟩
  rintro δ hδ hit ⟨x,hx,hm⟩
  obtain ⟨D,colors,tail⟩ := diagonal_row rows hδ hit
  obtain ⟨j,hj⟩ := tail x hx
  apply avoid x δ hδ _ hm
  intro i
  apply (Stationary.inter_club (colors i).1 (PcfProject.isClub_Ici j) hk).mono
  exact fun k h => ⟨hj i k h.1 h.2,(colors i).2 k h.1⟩

/-- The order of quantifiers gives a single cutoff for all colors at
each earlier target, with no size restriction on the palette. -/
theorem diagonal_hits (small : ∀ x : X, #(Iic x) < Order.cof X)
    (ht : Positive (coloredGuessIdeal hc S f c) T)
    (E : X → Set X) (hE : ∀ x, IsClub (E x)) :
    Positive (coloredGuessIdeal hc S f c)
      {δ ∈ S ∩ T | ∃ D : I → Set K, (∀ i, Stationary (D i) ∧ ∀ k ∈ D i, c k = i) ∧
        ∀ x < δ, ∃ j, ∀ i, ∀ k ∈ D i, j ≤ k → f δ (Order.succ k) ∈ E x} := by
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => Cardinal.lift_lt.mpr (small x))
  apply mt ((coloredGuessIdeal hc S f c).subset_small · ?_) (positive_successes hc ht (diag E hE))
  exact fun _ h => ⟨h.1,diagonal_row rows h.1.1 h.2⟩

end coloredGuessIdeal
end InfinitaryCombinatorics
