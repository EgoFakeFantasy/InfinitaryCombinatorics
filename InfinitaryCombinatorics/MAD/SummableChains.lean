import InfinitaryCombinatorics.Filters.DominationQuotient
import InfinitaryCombinatorics.PCF.EscapingRows

/-!
# Increasing and decreasing Katětov chains of length 𝔟

Use the increasing envelope from the ordinal product library, taking
subgraphs in one direction and complementary subgraphs in the other.
Together with the continuum antichain this gives Corollary 1 of
Guzmán-González and Meza-Alcántara, *Some Structural Aspects of the
Katětov Order on Borel Ideals* (2016).
-/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Invariants PCF
open scoped NNReal

/-- A chain of functions strictly increasing modulo finite reflects
the whole index order, including the reverse non-comparisons. -/
theorem domination_chain {I : Type} [LinearOrder I] {f : I → ℕ → ℕ}
    (strict : ∀ ⦃i j⦄, i < j → ∃ k, ∀ n ≥ k, f i n < f j n) (i j : I) :
    EventuallyLE (f i) (f j) ↔ i ≤ j := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra! l
    obtain ⟨m,hm⟩ := strict l
    exact (hm (max k m) (le_max_right _ _)).not_ge (hk _ (le_max_left _ _))
  · intro l
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨0,fun _ _ => le_rfl⟩
    obtain ⟨k,hk⟩ := strict lt
    exact ⟨k,fun _ hi => (hk _ hi).le⟩

/-- No identification of 𝔟 with ω₁ or 𝔡 is required. Both chains lie
in the very same family realizing the powerset quotient. -/
theorem summable_chains_boundingNumber :
    ∃ (S : SummableScale) (A : Point boundingNumber → Set ℕ),
      ∀ i j,
        (Katetov (summableIdeal (S.code (A i))) (summableIdeal (S.code (A j))) ↔ i ≤ j) ∧
        (Katetov (summableIdeal (S.code (A i)ᶜ)) (summableIdeal (S.code (A j)ᶜ)) ↔ j ≤ i) := by
  obtain ⟨S⟩ := SummableScale.nonempty
  obtain ⟨f,_,strict⟩ := OrdinalProduct.increasing_envelope fun _ _ => 0
  refine ⟨S,fun i => subgraphCode (f i),fun i j => ?_⟩
  constructor
  · exact S.katetov_iff.trans ((almostSubset_subgraphCode _ _).trans (domination_chain strict i j))
  · exact S.katetov_iff.trans (((modFin_le _ _).symm.trans (modFin_compl_le _ _)).trans
      ((almostSubset_subgraphCode _ _).trans (domination_chain strict j i)))

end InfinitaryCombinatorics.MADTheory
