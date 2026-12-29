import InfinitaryCombinatorics.MAD.ChainWidthMaximum
import InfinitaryCombinatorics.MAD.TraceMaximumLemma

/-!
# Residual width on a set of indices

All predicates use the original family of blocks. Restricting the
indices never changes the test on a retained block.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

def domain (C : ℕ → Set ℕ) (Y D : Set ℕ) : Set ℕ := Y ∩ ⋃ n ∈ D, C n

def grows (C : ℕ → Set ℕ) (Y D : Set ℕ) : Prop :=
  ∀ r : ℕ, {n ∈ D | (Y ∩ C n).ncard ≤ r}.Finite

def Residual (C : ℕ → Set ℕ) (A : Set (Set ℕ)) (Y D : Set ℕ) : Prop :=
  ∀ F : Set (Set ℕ), F.Finite → F ⊆ A → grows C (Y \ ⋃₀ F) D

end InfinitaryCombinatorics.MADTheory.BlockRows
