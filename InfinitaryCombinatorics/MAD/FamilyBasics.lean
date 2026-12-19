import InfinitaryCombinatorics.Foundations.FiniteSets

/-! The infinite-family AD convention of R0. The archived source is preserved separately. -/

namespace R0
open Set Cardinal
universe u

def AlmostDisjoint {X : Type u} (A : Set (Set X)) : Prop :=
  A.Infinite ∧ (∀ a ∈ A, a.Infinite) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a ∩ b).Finite

end R0
