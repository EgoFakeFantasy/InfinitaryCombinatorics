import InfinitaryCombinatorics.Principles.PrescribedCrossings
import InfinitaryCombinatorics.Principles.OverlappingPalettes

/-!
# Every point on a tail marks a whole guessing cell

On each prescribed domain and at every sufficiently high point, there
is a disjoint cell of rows having that point as a nonaccumulation point.
The successful rows in a cell are positive for the colored guessing
ideal on the original domain, for every target club.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {τ κ ν : Cardinal.{u}} {ι : Type u} {S : ι → Set (Point τ)}

theorem CrossingColors.marked_hits {I K : Type u} [LinearOrder K] [SuccOrder K]
    [WellFoundedLT K] [NoMaxOrder K] {hc : Order.cof (Point τ) ≠ ℵ₀}
    {f : Point τ → K → Point τ} {d : ι → K → I} {p : ι × Point τ → Set (Point τ)}
    (h : CrossingColors hc S f d p) (hk : Order.cof K ≠ ℵ₀) :
    ∃ (g : Point τ → K → Point τ) (a : Point τ), (∀ i, GuessesSuccessors (S i) g) ∧
      ∀ i b, a < b → ∀ E, IsClub E → Positive (coloredGuessIdeal hc (S i) g (d i))
        {δ ∈ p (i,b) | b ∈ range (g δ) ∧ b ∉ PcfProject.StrictLimitPoints (range (g δ)) ∧
          Disjoint (range (g δ)) (Ico a b) ∧ ColoredSuccessorHits (g δ) (d i) E} := by
  obtain ⟨g,a,one,rows,placed⟩ := h.all_crossings
  have guess (i : ι) := (h.guesses i).of_one_change hk rows one
  refine ⟨g,a,guess,fun i b lt E hE bad => ?_⟩
  have pos : Positive (coloredGuessIdeal hc (S i) g (d i)) (p (i,b)) := by
    rw [coloredGuessIdeal.of_one_change hc hk one]
    exact h.positive (i,b)
  apply coloredGuessIdeal.positive_successes hc pos hE
  apply (coloredGuessIdeal hc (S i) g (d i)).subset_small bad
  rintro δ ⟨⟨m,cell⟩,hit⟩
  obtain ⟨mem,iso,gap⟩ := (placed (i,b) lt δ cell).isolated ((guess i).rows δ m) lt
  exact ⟨cell,mem,iso,gap,hit⟩

/-- No restriction on the gap and no palette hypothesis is needed for
the uncolored statement. One can request b after seeing the enumeration. -/
theorem shelah_marked_successor_guessing (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : τ.IsRegular) (gap : κ < τ) (few : #ι < τ) (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) κ) :
    ∃ (g : Point τ → Point κ → Point τ) (p : ι × Point τ → Set (Point τ)) (a : Point τ),
      (∀ i, GuessesSuccessors (S i) g) ∧ (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧
      ∀ i b, a < b → GuessesSuccessors
        {δ ∈ p (i,b) | b ∈ range (g δ) ∧ b ∉ PcfProject.StrictLimitPoints (range (g δ)) ∧
          Disjoint (range (g δ)) (Ico a b)} g := by
  let := Cardinal.noMaxOrder hk.aleph0_le
  have hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht (hu.trans gap)
  have ck := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  obtain ⟨f,_,_,guess,_⟩ := shelah_overlapping_successor_guessing hk hu ht gap few hs band
  let d (_ : ι) (_ : Point κ) : ULift.{u} Unit := ⟨()⟩
  have proper (i : ι) : (coloredGuessIdeal hc (S i) f (d i)).IsProper := by
    apply (coloredGuessIdeal.proper_iff hc (guess i).rows).mpr
    intro E hE
    apply ((guess i).guesses E hE).mono
    rintro δ ⟨m,hit⟩
    exact ⟨m,fun _ => Stationary.mono hit fun _ t => ⟨t,Subsingleton.elim _ _⟩⟩
  obtain ⟨p,h⟩ := CrossingColors.of_proper (d := d) ht few ((mk_ord_toType _).trans_lt gap)
    ck guess proper
  obtain ⟨g,a,guesses,all⟩ := h.marked_hits ck
  refine ⟨g,p,a,guesses,h.sub,h.apart,fun i b lt => ⟨?_,?_⟩⟩
  · exact fun δ m => (guesses i).rows δ (h.sub (i,b) m.1)
  intro E hE
  apply ((coloredGuessIdeal.positive_iff_stationary hc (guesses i).rows).mp
    (all i b lt E hE) univ IsClub.univ).mono
  rintro δ ⟨⟨_,cell,mem,iso,hole,hit⟩,_⟩
  exact ⟨⟨cell,mem,iso,hole⟩,(hit ⟨()⟩).mono fun _ m => m.1⟩

/-- Any nonempty finite set of colors works at a successor cofinality,
including for κ many overlapping domains at τ = κ⁺. -/
theorem shelah_marked_finite_colors (hn : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (gap : Order.succ ν < τ) (few : #ι < τ) (hs : ∀ i, Stationary (S i))
    (band : ∀ i, S i ⊆ CofinalityPoints (Point τ) (Order.succ ν))
    (I : Type u) [Nonempty I] [Finite I] :
    let hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht
      ((hn.trans_lt (Order.lt_succ ν)).trans gap)
    ∃ (g : Point τ → Point (Order.succ ν) → Point τ) (d : ι → Point (Order.succ ν) → I)
      (p : ι × Point τ → Set (Point τ)) (a : Point τ),
      (∀ i, GuessesSuccessors (S i) g) ∧ (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧
      ∀ i b, a < b → ∀ E, IsClub E → Positive (coloredGuessIdeal hc (S i) g (d i))
        {δ ∈ p (i,b) | b ∈ range (g δ) ∧ b ∉ PcfProject.StrictLimitPoints (range (g δ)) ∧
          Disjoint (range (g δ)) (Ico a b) ∧ ColoredSuccessorHits (g δ) (d i) E} := by
  intro hc
  have hu := hn.trans_lt (Order.lt_succ ν)
  let := Cardinal.noMaxOrder hu.le
  obtain ⟨_,d,p,h⟩ := shelah_overlapping_small_palette hn ht gap few hs band I
    (Or.inl inferInstance)
  obtain ⟨g,a,guess,all⟩ := h.marked_hits
    (PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt (isRegular_succ hn) hu)
  exact ⟨g,d,p,a,guess,h.sub,h.apart,all⟩

end InfinitaryCombinatorics
