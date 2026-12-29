import InfinitaryCombinatorics.Principles.OverlappingSuccessors
import InfinitaryCombinatorics.Principles.FixedColorSplitting

/-!
# Fixed nonaccumulation points in simultaneous colored guessing

Different domains may have different fixed colorings. Refine their
positive sets at a common threshold so each resulting cell prescribes
an actual nonaccumulation point of the unchanged row. Distinct cells
have distinct points, cofinal in the ambient order for each domain.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {τ : Cardinal.{u}} {ι I K : Type u} [LinearOrder K] [SuccOrder K]

/-- All the cells come from the same row matrix. The ideal used for
each cell is the original colored ideal on its whole prescribed domain. -/
structure CrossingColors (hc : Order.cof (Point τ) ≠ ℵ₀) (S : ι → Set (Point τ))
    (f : Point τ → K → Point τ) (d : ι → K → I) (p : ι × Point τ → Set (Point τ)) : Prop where
  guesses : ∀ i, GuessesSuccessors (S i) f
  sub : ∀ r, p r ⊆ S r.1
  apart : Pairwise (fun r t => Disjoint (p r) (p t))
  positive : ∀ r : ι × Point τ, Positive (coloredGuessIdeal hc (S r.1) f (d r.1)) (p r)
  crossing : ∃ (a : Point τ) (e : ι × Point τ ↪ Point τ),
    (∀ r, a < e r ∧ r.2 < e r) ∧
    ∀ r, p r = {δ ∈ S r.1 | FirstCrossing (f δ) δ a (e r)}

variable {S : ι → Set (Point τ)} {f : Point τ → K → Point τ}
  {d : ι → K → I} {p : ι × Point τ → Set (Point τ)} {hc : Order.cof (Point τ) ≠ ℵ₀}

namespace CrossingColors

/-- For all rows of each cell, the distinguished point belongs to the
row and there is no intervening row point from the common threshold on. -/
theorem fixed_points (h : CrossingColors hc S f d p) :
    ∃ (a : Point τ) (e : ι × Point τ ↪ Point τ), (∀ r, a < e r ∧ r.2 < e r) ∧
      ∀ r, ∀ δ ∈ p r, e r ∈ range (f δ) ∧ e r ∉ PcfProject.StrictLimitPoints (range (f δ)) ∧
        Disjoint (range (f δ)) (Ico a (e r)) := by
  obtain ⟨a,e,high,eq⟩ := h.crossing
  refine ⟨a,e,high,?_⟩
  intro r δ hδ
  have row := (h.guesses r.1).rows δ (h.sub r hδ)
  rw [eq] at hδ
  obtain ⟨_,_,k,hk,first⟩ := hδ.2
  have gap : Disjoint (range (f δ)) (Ico a (e r)) := by
    apply disjoint_left.mpr
    rintro _ ⟨l,rfl⟩ ⟨lo,lt⟩
    exact (row.below l).not_ge (first l (row.strict.lt_iff_lt.mp (lt.trans_eq hk.symm)) lo)
  refine ⟨⟨k,hk⟩,?_,gap⟩
  intro acc
  obtain ⟨x,hx,l,u⟩ := acc.2 a (high r).1
  exact disjoint_left.mp gap hx ⟨l.le,u⟩

variable [Nonempty I]

/-- Work with a prescribed common enumeration and prescribed local
colorings without thinning or changing any row. -/
theorem of_proper [WellFoundedLT K] (ht : τ.IsRegular) (few : #ι < τ)
    (short : #K < τ) (hk : Order.cof K ≠ ℵ₀)
    (guess : ∀ i, GuessesSuccessors (S i) f)
    (proper : ∀ i, (coloredGuessIdeal hc (S i) f (d i)).IsProper) :
    ∃ p, CrossingColors hc S f d p := by
  let J (i) := coloredGuessIdeal hc (S i) f (d i)
  have data (i) := coloredGuessIdeal.normal_bounded hc ht hk (guess i).rows (c := d i)
  have pos (i) : Positive (J i) (S i) := by
    apply (coloredGuessIdeal.positive_iff_stationary hc (guess i).rows).mpr
    simpa only [inter_self] using
      (coloredGuessIdeal.proper_iff hc (guess i).rows).mp (proper i)
  have cross (i) (δ) (hδ : δ ∈ S i) (a) (ha : a < δ) :
      ∃ k, a ≤ f δ k ∧ f δ k < δ := by
    have row := (guess i).rows δ hδ
    obtain ⟨k,hk'⟩ := row.above a ha
    exact ⟨k,hk'.le,row.below k⟩
  obtain ⟨p,sub,apart,positive,cut⟩ := disjoint_crossing_refinement ht few short J
    (fun i => (data i).1) (fun i => (data i).2) S pos f cross
  exact ⟨p,guess,sub,apart,positive,cut⟩

/-- The cells are disjoint, so the domain colorings also give a single
row-dependent coloring with positive successes on every original domain. -/
theorem row_colors (h : CrossingColors hc S f d p) [Nonempty (Point τ)] :
    ∃ c : Point τ → K → I, (∀ r, ∀ δ ∈ p r, c δ = d r.1) ∧
      ColoredSuccessorCells p f c ∧
      ∀ i E, IsClub E → Positive (coloredGuessIdeal hc (S i) f (d i))
        {δ ∈ S i | c δ = d i ∧ ColoredSuccessorHits (f δ) (c δ) E} := by
  classical
  let c (δ : Point τ) : K → I :=
    if m : ∃ r, δ ∈ p r then d m.choose.1 else fun _ => Classical.choice ‹Nonempty I›
  have eq (r) (δ) (mem : δ ∈ p r) : c δ = d r.1 := by
    have m : ∃ r, δ ∈ p r := ⟨r,mem⟩
    have same : m.choose = r := by
      by_contra ne
      exact disjoint_left.mp (h.apart ne) m.choose_spec mem
    simp only [c,dite_eq_left m,same]
  have hits (r) (E) (hE : IsClub E) :
      Stationary {δ ∈ p r | ColoredSuccessorHits (f δ) (c δ) E} := by
    apply ((coloredGuessIdeal.positive_iff_stationary hc (h.guesses r.1).rows).mp
      (h.positive r) E hE).mono
    rintro δ ⟨⟨_,mem⟩,hit⟩
    exact ⟨mem,by rwa [eq r δ mem]⟩
  refine ⟨c,eq,⟨?_,fun r => ⟨d r.1,eq r⟩,fun E hE r => hits r E hE⟩,?_⟩
  · intro r
    refine ⟨fun δ m => (h.guesses r.1).rows δ (h.sub r m),fun E hE => ?_⟩
    apply (hits r E hE).mono
    exact fun _ m => ⟨m.1,(m.2 (Classical.choice ‹Nonempty I›)).mono fun _ t => t.1⟩
  intro i E hE small
  let r := (i,Classical.choice ‹Nonempty (Point τ)›)
  apply coloredGuessIdeal.positive_successes hc (h.positive r) hE
  apply (coloredGuessIdeal hc (S i) f (d i)).subset_small small
  rintro δ ⟨⟨mem,inCell⟩,hit⟩
  exact ⟨mem,eq r δ inCell,by rwa [eq r δ inCell]⟩

omit [Nonempty I] in
/-- One stationary set for each color works for all earlier targets.
The target sequence may vary from cell to cell. -/
theorem diagonal (h : CrossingColors hc S f d p) (ht : τ.IsRegular)
    (E : ι × Point τ → Point τ → Set (Point τ)) (hE : ∀ r x, IsClub (E r x)) :
    ∀ r : ι × Point τ, Positive (coloredGuessIdeal hc (S r.1) f (d r.1))
      {δ ∈ p r | ∃ D : I → Set K, (∀ i, Stationary (D i) ∧ ∀ k ∈ D i, d r.1 k = i) ∧
        ∀ x < δ, ∃ j, ∀ i, ∀ k ∈ D i, j ≤ k → f δ (Order.succ k) ∈ E r x} := by
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  intro r bad
  apply coloredGuessIdeal.diagonal_hits hc (h.guesses r.1).rows small (h.positive r) (E r) (hE r)
  exact (coloredGuessIdeal hc (S r.1) f (d r.1)).subset_small bad fun _ m => ⟨m.1.2,m.2⟩

end CrossingColors
end InfinitaryCombinatorics
