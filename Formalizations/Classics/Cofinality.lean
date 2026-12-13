import InfinitaryCombinatorics.Invariants.Cofinality
import Mathlib.SetTheory.Cardinal.Regular

namespace InfinitaryCombinatorics.Formalizations.Classics
open Set Cardinal Invariants

/-- Decompose a witness into small pieces indexed by its cofinality. -/
theorem small_cover {F : Set (ℕ → ℕ)} {κ : Cardinal} (he : #F = κ) (hk : ℵ₀ ≤ κ) :
    ∃ S : Set κ.ord.ToType, #S = κ.ord.cof ∧ ∃ D : S → Set (ℕ → ℕ),
      (∀ i, #(D i) < κ) ∧ ∀ f ∈ F, ∃ i, f ∈ D i :=
  Relational.small_pieces he hk

theorem small_bound {F : Set (ℕ → ℕ)} (h : #F < boundingNumber) :
    ∃ g, ∀ f ∈ F, EventuallyLE f g :=
  Relational.bounded_small (R := EventuallyLE) h

theorem bounding_regular : boundingNumber.IsRegular := boundingNumber_regular

theorem bounding_le_cof_dominating : boundingNumber ≤ dominatingNumber.ord.cof :=
  boundingNumber_le_cof_dominatingNumber

end InfinitaryCombinatorics.Formalizations.Classics
