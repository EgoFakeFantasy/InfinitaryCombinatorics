import InfinitaryCombinatorics.Principles.FirstCrossingPalette
import InfinitaryCombinatorics.Principles.CrossingColors

/-!
# One index coloring on all the prescribed domains

The color function depends only on the position in the row. It is
shared across all rows, all domains, all refined cells and all clubs.
For finitely many domains and colors this holds at the direct successor.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {A I : Type u}

theorem GuessesSuccessors.shared_palette {X K : Type u}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder K] [SuccOrder K]
    {S : A → Set X} {f : X → K → X} (guess : ∀ i, GuessesSuccessors (S i) f)
    (hc : Order.cof X ≠ ℵ₀) {C : Set (K → I)} (small : #C < Order.cof X)
    (split : ∀ T : A → Set K, (∀ i, Stationary (T i)) →
      ∃ c ∈ C, ∀ i j, Stationary {k ∈ T i | c k = j}) :
    ∃ c ∈ C, ∀ i, (coloredGuessIdeal hc (S i) f c).IsProper := by
  by_contra bad
  have miss (c : C) : ∃ i E, IsClub E ∧
      ∀ δ ∈ S i, ¬ ColoredSuccessorHits (f δ) c.val E := by
    by_contra none
    apply bad
    refine ⟨c.val,c.property,fun i sm => ?_⟩
    obtain ⟨E,hE,avoid⟩ := sm
    exact none ⟨i,E,hE,fun δ hδ hit => avoid δ hδ hit trivial⟩
  choose request E club avoid using miss
  let F := ⋂ c, E c
  have hF : IsClub F := IsClub.iInter hc (Cardinal.lift_lt.mpr small) club
  have row (i : A) : ∃ δ ∈ S i, SuccessorHits (f δ) F := by
    obtain ⟨δ,hδ,_⟩ := (guess i).guesses F hF univ IsClub.univ
    exact ⟨δ,hδ⟩
  choose δ mem hit using row
  obtain ⟨c,live,all⟩ := split (fun i => {k | f (δ i) (Order.succ k) ∈ F}) hit
  let p : C := ⟨c,live⟩
  apply avoid p _ (mem (request p))
  intro j
  exact (all (request p) j).mono fun _ h => ⟨iInter_subset E p h.1,h.2⟩

variable {ν τ : Cardinal.{u}}

/-- Simultaneous splitting is required only for the number of original
domains, even though each one receives τ disjoint positive cells. -/
theorem shelah_shared_successor_colors (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (gap : Order.succ ν < τ) (few : #A < Order.succ ν) {S : A → Set (Point τ)}
    (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) (Order.succ ν))
    (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν)
    (small : (Order.succ ν) ^ #(A × I) < τ) :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I)
      (p : A × Point τ → Set (Point τ)), CrossingColors hc S f (fun _ => c) p ∧
      ∀ i E, IsClub E → Stationary {δ ∈ S i | ColoredSuccessorHits (f δ) c E} := by
  intro hc
  have hu := hn.trans_lt (Order.lt_succ ν)
  obtain ⟨f,_,_,guess,_⟩ := shelah_overlapping_successor_guessing (isRegular_succ hn)
    hu ht gap (few.trans gap) hs band
  obtain ⟨C,size,split⟩ := stationary_simultaneous_palette hn A I few hi
  have cf : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  obtain ⟨c,_,proper⟩ := GuessesSuccessors.shared_palette guess hc
    ((size.trans_lt (max_lt gap small)).trans_eq cf.symm) split
  have hk := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt (isRegular_succ hn) hu
  obtain ⟨p,hp⟩ := CrossingColors.of_proper (d := fun _ => c) ht (few.trans gap)
    ((mk_ord_toType _).trans_lt gap) hk guess proper
  exact ⟨f,c,p,hp,fun i => (coloredGuessIdeal.proper_iff hc (guess i).rows).mp (proper i)⟩

theorem shelah_shared_finite_colors (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (gap : Order.succ ν < τ) [Finite A] {S : A → Set (Point τ)}
    (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) (Order.succ ν))
    (I : Type u) [Nonempty I] [Finite I] :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → I)
      (p : A × Point τ → Set (Point τ)), CrossingColors hc S f (fun _ => c) p ∧
      ∀ i E, IsClub E → Stationary {δ ∈ S i | ColoredSuccessorHits (f δ) c E} := by
  let := Fintype.ofFinite (A × I)
  have hu := hn.trans_lt (Order.lt_succ ν)
  have few : #A < Order.succ ν := (mk_lt_aleph0_iff.mpr inferInstance).trans hu
  have hi : #I ≤ Order.succ ν := (mk_lt_aleph0_iff.mpr inferInstance).le.trans hu.le
  refine shelah_shared_successor_colors hn ht gap few hs band I hi ?_
  rw [mk_fintype,power_natCast]
  exact (Cardinal.power_nat_le hu.le).trans_lt gap

end InfinitaryCombinatorics
