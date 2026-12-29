import InfinitaryCombinatorics.Principles.CrossingColors
import InfinitaryCombinatorics.Principles.PaletteSuccessors

/-!
# Small palettes on prescribed overlapping domains

Each domain chooses one coloring from the same palette. This choice
is valid on all its refined cells and is made before the target clubs.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal Invariants
universe u
variable {ν κ τ : Cardinal.{u}} {ι : Type u}

theorem shelah_crossing_of_palette {I : Type u} [Nonempty I] (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : τ.IsRegular) (gap : κ < τ) (few : #ι < τ) {S : ι → Set (Point τ)}
    (hs : ∀ i, Stationary (S i)) (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) κ)
    {C : Set (Point κ → I)} (small : #C < τ)
    (split : ∀ T : Set (Point κ), Stationary T → ∃ c ∈ C, ∀ i, Stationary {k ∈ T | c k = i}) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht (hu.trans gap)
    ∃ (f : Point τ → Point κ → Point τ) (d : ι → Point κ → I)
      (p : ι × Point τ → Set (Point τ)), (∀ i, d i ∈ C) ∧ CrossingColors hc S f d p := by
  intro hc
  obtain ⟨f,_,_,guess,_⟩ := shelah_overlapping_successor_guessing hk hu ht gap few hs band
  have cf : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  choose d mem hit using fun i => (guess i).common_colors hc (small.trans_eq cf.symm) split
  have proper (i) : (coloredGuessIdeal hc (S i) f (d i)).IsProper :=
    (coloredGuessIdeal.proper_iff hc (guess i).rows).mpr (fun E hE => (hit i E hE).2)
  obtain ⟨p,hp⟩ := CrossingColors.of_proper ht few ((mk_ord_toType _).trans_lt gap)
    (PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu) guess proper
  exact ⟨f,d,p,mem,hp⟩

/-- Includes the direct successor. No exponent involving the number of
prescribed domains is required for these domain-dependent colorings. -/
theorem shelah_overlapping_small_palette (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (gap : Order.succ ν < τ) (few : #ι < τ) {S : ι → Set (Point τ)}
    (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) (Order.succ ν))
    (I : Type u) [Nonempty I]
    (palette : (Finite I) ∨
      (Countable I ∧ Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) < τ) ∨
      ((#I).IsRegular ∧ #I ≤ Order.succ ν ∧ 2 ^ #I < τ)) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (d : ι → Point (Order.succ ν) → I)
      (p : ι × Point τ → Set (Point τ)), CrossingColors hc S f d p := by
  intro hc
  have hu := hn.trans_lt (Order.lt_succ ν)
  have candidates : ∃ C : Set (Point (Order.succ ν) → I), #C < τ ∧
      ∀ T : Set (Point (Order.succ ν)), Stationary T →
        ∃ c ∈ C, ∀ i, Stationary {k ∈ T | c k = i} := by
    rcases palette with fin | ⟨cnt,small⟩ | ⟨reg,le,small⟩
    · let := fin
      let := Fintype.ofFinite I
      have le : #I ≤ Order.succ ν := (mk_lt_aleph0_iff.mpr inferInstance).le.trans hu.le
      obtain ⟨C,size,hit⟩ := stationary_successor_colors (X := Point (Order.succ ν))
        hn (Ordinal.type_toType _) I (le.trans_eq (mk_ord_toType _).symm)
      have pow : (Order.succ ν) ^ #I ≤ Order.succ ν := by
        rw [mk_fintype,power_natCast]
        exact Cardinal.power_nat_le hu.le
      rw [mk_ord_toType] at size
      exact ⟨C,size.trans_lt (pow.trans_lt gap),hit⟩
    · let := cnt
      obtain ⟨C,size,hit⟩ := stationary_countable_colors_of_bound hn
        (le_max_left _ _) (le_max_right _ _) I
      exact ⟨C,size.trans_lt (max_lt gap small),hit⟩
    obtain ⟨C,size,hit⟩ := stationary_regular_colors_of_bound hn
      (le_max_left _ _) reg le (le_max_right _ _)
    exact ⟨C,size.trans_lt (max_lt gap small),hit⟩
  obtain ⟨C,size,split⟩ := candidates
  obtain ⟨f,d,p,_,h⟩ := shelah_crossing_of_palette (isRegular_succ hn) hu ht gap few
    hs band size split
  exact ⟨f,d,p,h⟩

end InfinitaryCombinatorics
