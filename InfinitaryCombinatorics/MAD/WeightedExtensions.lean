import InfinitaryCombinatorics.MAD.WeightLevels
import InfinitaryCombinatorics.MAD.LocalizedPIdeal

/-!
# Weighted width after adjoining an almost disjoint family

An arbitrary AD extension of a proper weighted width ideal has positive
pseudointersections. On every positive restriction the P-ideal property
fails, even when only finitely many generators remain active.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ} {A : Set (Set ℕ)}

theorem ADMod.weighted_pPlus (ha : ADMod (weightedWidth C h) A)
    (pos : ∀ n, 0 < h n) (ok : (weightedWidth C h).IsProper) :
    PositivePseudointersections (generatedMod (weightedWidth C h) A) :=
  ha.generatedMod_pPlus (weightedWidth.admissible pos ok)
    (weightedWidth.fsigma _ _).positivePseudointersections

theorem ADMod.weighted_not_pIdeal (ha : ADMod (weightedWidth C h) A)
    (hc : ∀ n, (C n).Finite) (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : ∀ n, 0 < h n) {Z : Set ℕ}
    (live : Positive (generatedMod (weightedWidth C h) A) Z) :
    ¬ PIdeal ((generatedMod (weightedWidth C h) A).localize (· ∈ Z)) := by
  have ok : (weightedWidth C h).IsProper := fun hs => live
    (le_generatedMod _ _ _ ((weightedWidth C h).subset_small hs fun _ _ => trivial))
  exact ha.not_pIdeal_localize_of_nowhere (weightedWidth.admissible pos ok)
    (fun _ => weightedWidth.not_pIdeal_localize hc dis pos) live

end InfinitaryCombinatorics.MADTheory
