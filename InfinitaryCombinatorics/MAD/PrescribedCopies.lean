import InfinitaryCombinatorics.MAD.PrescribedSelectors
import InfinitaryCombinatorics.MAD.SelectorAssembly

/-!
# Marked copies using a prescribed free ultrafilter

One tree works before p is specified. Its copies may depend on p,
but all those copies use the same p and the same stock of old members.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Invariants Cardinal TopologicalSpace

variable {K : Type} [TopologicalSpace K] {C : FinSequence ℕ}
  {U A H : Set (Set ℕ)} {I : Set ℕ} {mark : U → K}

namespace MarkedSelectorData

variable (P : MarkedSelectorData C U I mark)

theorem copies_fixed (inc : U ⊆ A) (ha : ADFamily A) (p : FreeUltra)
    (large : P.D ∈ p.val) (wide : #(P.tree.unboundedAt p A) < covDfin)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠) :
    Nonempty (SelectorCopies P p A H) :=
  P.assemble inc p large small few (P.tree.selector_exceptions_fixed inc ha p large wide small)

/-- A smaller bound on all active members subsumes the width hypothesis. -/
theorem copies_fixed_of_few_active (inc : U ⊆ A) (ha : ADFamily A) (p : FreeUltra)
    (large : P.D ∈ p.val) (small : #{b ∈ A | R0.trace C b ∈ p.val} < covDfin)
    (few : #H < 𝔠) :
    Nonempty (SelectorCopies P p A H) :=
  P.copies_fixed inc ha p large
    ((mk_le_mk_of_subset (P.tree.unboundedAt_subset_active p A)).trans_lt small)
    (small.trans_le (covDfin_le_dominatingNumber.trans dominating_le_continuum)) few

theorem covDfin_le_unboundedAt_of_no_copies (inc : U ⊆ A) (ha : ADFamily A)
    (p : FreeUltra) (large : P.D ∈ p.val)
    (small : #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠) (few : #H < 𝔠)
    (fail : ¬ Nonempty (SelectorCopies P p A H)) :
    covDfin ≤ #(P.tree.unboundedAt p A) :=
  le_of_not_gt fun wide => fail (P.copies_fixed inc ha p large wide small few)

end MarkedSelectorData

/-- The marked data and the common block set are fixed before the
ultrafilter and the additional forbidden family are chosen. -/
theorem marked_copies_fixed_of_centered [PolishSpace K] {S : Set (Set ℕ)}
    (inc : U ⊆ A) (ha : ADFamily A) (mark : U → K)
    (cen : R0.Centered S) (many : ¬ S.Countable)
    (realize : ∀ s ∈ S, ∃ b ∈ U, s = I ∩ R0.trace C b) :
    ∃ P : MarkedSelectorData C U I mark, P.D.Infinite ∧ P.D ⊆ I ∧ P.stock.Countable ∧
      ∀ p : FreeUltra, P.D ∈ p.val → #(P.tree.unboundedAt p A) < covDfin →
        #{b ∈ A | R0.trace C b ∈ p.val} < 𝔠 →
        ∀ H : Set (Set ℕ), #H < 𝔠 → Nonempty (SelectorCopies P p A H) := by
  obtain ⟨P⟩ := marked_selector_data_of_centered (ha.mono inc) mark cen many realize
  exact ⟨P,P.infinite,P.subset,P.stock_countable,
    fun p large wide small _ few => P.copies_fixed inc ha p large wide small few⟩

end InfinitaryCombinatorics.MADTheory
