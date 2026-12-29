import InfinitaryCombinatorics.MAD.PositiveKernelTest
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Bounded intersections with all outputs at once

An ordinary almost disjoint family may include sets of bounded width.
Dropping those generators leaves the generated ideal unchanged. No
assumption on the cardinality of the family or of the active support
is used. The bound on the intersection may depend on the output.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal TopologicalSpace

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {A : Set (Set ℕ)} {Z : Set ℕ} {D : X → Set ℕ} {C : ℕ → Set ℕ}

theorem avoid_open_traces_of_ad {J : SetIdeal ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
    (ha : ADFamily A) (h : BlockPresentation J C B) (hj : Admissible J)
    (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    (hz : Positive (generatedMod J A) Z)
    (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, (generatedMod J A).Small (· ∈ (D p ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ p, J.Small (· ∈ (Y ∩ D p : Set ℕ)) := by
  rw [← generatedMod_active J A] at hz hs ⊢
  exact (adMod_active hj ha).avoid_open_traces h hj hb hz op hs

theorem avoid_block_width (ha : ADFamily A)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (hb : ∀ F : Set X, IsClosed F → BaireSpace F)
    (hz : Positive (generatedMod (blockWidth C) A) Z)
    (op : ∀ n, IsOpen {p | n ∈ D p})
    (hs : ∀ p, (generatedMod (blockWidth C) A).Small (· ∈ (D p ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod (blockWidth C) A) Y ∧
      ∀ p, ∃ k : ℕ, ∀ n, (Y ∩ D p ∩ C n).encard ≤ k := by
  have proper : (blockWidth C).IsProper := fun t =>
    hz (le_generatedMod _ _ _ ((blockWidth C).subset_small t fun _ _ => trivial))
  exact avoid_open_traces_of_ad ha (blockWidth_presentation hc hl)
    (blockWidth_admissible proper) hb hz op hs

end InfinitaryCombinatorics.MADTheory
