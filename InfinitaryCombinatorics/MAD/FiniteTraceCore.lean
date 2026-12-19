import InfinitaryCombinatorics.Foundations.FiniteSets

/-! Finite blocks, retained traces and centeredness from R0, reused by the native MAD library. -/

namespace R0
open Set Cardinal
universe u

structure FinSequence (X : Type u) where
  block : ℕ → Set X
  finite : ∀ n, (block n).Finite
  nonempty : ∀ n, (block n).Nonempty
  disjoint : ∀ n m, n ≠ m → Disjoint (block n) (block m)

def trace {X : Type u} (C : FinSequence X) (a : Set X) : Set ℕ :=
  {n | (a ∩ C.block n).Nonempty}

def retainedTraces {X : Type u} (C : FinSequence X) (A : Set (Set X))
    (i : Set ℕ) : Set (Set ℕ) :=
  {t | t.Infinite ∧ ∃ a ∈ A, t = i ∩ trace C a}

/-- Every nonempty finite subfamily has infinite intersection.
The empty family is centered. -/
def Centered (T : Set (Set ℕ)) : Prop :=
  ∀ F : Set (Set ℕ), F ⊆ T → F.Finite → F.Nonempty → (⋂ t ∈ F, t).Infinite

def FinIntersecting {X : Type u} (A : Set (Set X)) : Prop :=
  ∀ C : FinSequence X, ∃ i : Set ℕ, i.Infinite ∧ Centered (retainedTraces C A i)

end R0
