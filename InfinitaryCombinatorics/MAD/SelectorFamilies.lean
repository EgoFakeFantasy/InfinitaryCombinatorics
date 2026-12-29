import InfinitaryCombinatorics.MAD.AlignedSelectors
import InfinitaryCombinatorics.MAD.RelativeSplitting
import InfinitaryCombinatorics.MAD.SelectorClosedCopies

/-!
# A common ultrafilter for marked copies with positive selectors

First choose one marked tree, then align the actual depths and choose
one free ultrafilter on the block indices. Only at this stage is the
bound on active members needed. Every specified small family of traces
can then be avoided using those same choices.

For a resulting family Q, the following consequences hold for every
Cantor index i.

* Q.triple_embedding i and Q.trace_embedding i give closed embeddings
  into the stated product and into its trace factor on I.
* Q.marked, Q.triple_overlap and Q.eventually_different give the
  common countable stock, finite overlaps and selector separation.
* Q.missing, Q.avoid, Q.selected_misses and Q.selected_positive apply
  to every infinite input, on every large restriction for the same p.
* Q.member_closed_rat i and Q.trace_closed_rat i identify the old
  images as relatively closed copies of the rationals.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Invariants Cardinal TopologicalSpace

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
    {U A S : Set (Set ℕ)} {I : Set ℕ}

/-- Distinct indices represent distinct compact images, even when
some finite inputs have the same marked value in different copies. -/
theorem SelectorCopies.continuum_many {mark : U → K} {P : MarkedSelectorData C U I mark}
    {p : FreeUltra} {H : Set (Set ℕ)} (Q : SelectorCopies P p A H) :
    #(range fun i => range (P.triple ∘ Q.path i)) = 𝔠 := by
  have size : #(ℕ → Bool) = 𝔠 := by
    simp only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0]
  let : Infinite (ℕ → Bool) := aleph0_le_mk_iff.mp (aleph0_le_continuum.trans size.ge)
  have inj : Function.Injective (fun i => range (P.triple ∘ Q.path i)) := by
    intro i j eq
    by_contra ne
    have fin := (Q.triple_overlap ne).1
    change range (P.triple ∘ Q.path i) = range (P.triple ∘ Q.path j) at eq
    rw [eq,inter_self] at fin
    exact (infinite_range_of_injective (P.triple_injective.comp (Q.injective j))) fin
  simpa only [lift_id,size] using! mk_range_eq_of_injective inj

/-- The form for an already chosen tree measures width only on
the selected points. The size hypothesis concerns only the resulting p. -/
theorem MarkedSelectorData.copies_of_width {mark : U → K}
    (P : MarkedSelectorData C U I mark) (inc : U ⊆ A) (ha : ADFamily A)
    (wide : #{b ∈ A | Positive (blockWidth P.tree.points) b} < dominatingNumber) :
    ∃ p : FreeUltra, P.D ∈ p.val ∧
      (#{b ∈ A | R0.trace C b ∈ p.val} < 𝔠 →
        ∀ H : Set (Set ℕ), #H < 𝔠 → Nonempty (SelectorCopies P p A H)) := by
  obtain ⟨d,p,cd,di,df,large,ex⟩ := P.tree.selector_exceptions inc ha wide
  exact ⟨p,large,fun small _ few =>
    P.assemble inc p large small few ⟨d,cd,di,df,ex small⟩⟩

variable [PolishSpace K]

/-- Simultaneous marked copies from an uncountable centered family of
distinct traces. The original family need only be almost disjoint.
The tree, the infinite set D and the ultrafilter precede the choice of H. -/
theorem selector_copies_of_centered (ha : ADFamily A) (inc : U ⊆ A) (mark : U → K)
    (cen : R0.Centered S) (many : ¬ S.Countable)
    (realize : ∀ s ∈ S, ∃ b ∈ U, s = I ∩ R0.trace C b)
    (wide : #{b ∈ A | ¬ ∃ r : ℕ, ∀ n ∈ I, (b ∩ C.block n).encard ≤ r} < dominatingNumber)
    (small : ∀ p : FreeUltra, I ∈ p.val → #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) :
    ∃ (P : MarkedSelectorData C U I mark) (p : FreeUltra), P.D ∈ p.val ∧
      ∀ H : Set (Set ℕ), #H < 𝔠 → Nonempty (SelectorCopies P p A H) := by
  obtain ⟨P⟩ := marked_selector_data_of_centered (ha.mono inc) mark cen many realize
  obtain ⟨p,large,copies⟩ :=
    P.copies_of_width inc ha (P.tree.wide_lt_of_blocks P.inside wide)
  have live : I ∈ p.val := mem_of_superset (f := (p.val : Filter ℕ)) large P.subset
  exact ⟨P,p,large,copies (small p live)⟩

/-- Relative splitting supplies the uncountable centered family without
any regularity assumption on the set of traces or the marking map. -/
theorem selector_copies_of_relative_splitting (ha : ADFamily A) (inc : U ⊆ A)
    (mark : U → K) (inf : I.Infinite)
    (split : ∀ Z ⊆ I, Z.Infinite → ∃ b ∈ U, R0.Splits (R0.trace C b) Z)
    (wide : #{b ∈ A | ¬ ∃ r : ℕ, ∀ n ∈ I, (b ∩ C.block n).encard ≤ r} < dominatingNumber)
    (small : ∀ p : FreeUltra, I ∈ p.val → #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) :
    ∃ (P : MarkedSelectorData C U I mark) (p : FreeUltra), P.D ∈ p.val ∧
      ∀ H : Set (Set ℕ), #H < 𝔠 → Nonempty (SelectorCopies P p A H) := by
  obtain ⟨S,cen,many,realize⟩ := centered_traces_of_relative_splitting inf split
  exact selector_copies_of_centered ha inc mark cen many realize wide small

end InfinitaryCombinatorics.MADTheory
