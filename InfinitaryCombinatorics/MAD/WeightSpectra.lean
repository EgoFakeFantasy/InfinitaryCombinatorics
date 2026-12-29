import InfinitaryCombinatorics.MAD.WeightDegree
import InfinitaryCombinatorics.MAD.WeightedExtensions

/-!
# A fixed partition for the three orders on tall Fσ ideals

Only the allowance varies with the subset of ℕ. All codes have
positive pseudointersections. None admits a positive restriction
that is a P-ideal.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set MADTheory

theorem nowhere (s : Set ℕ) {X : Set ℕ} (live : Positive (ideal s) X) :
    ¬ PIdeal ((ideal s).localize (· ∈ X)) :=
  not_pIdeal_localize fin dis (pos s) live

theorem not_pIdeal_code (s : Set ℕ) : ¬ PIdeal (ideal s) :=
  not_pIdeal fin dis (pos s) (properties s).1.1

theorem spectrum :
    ∃ J : Set ℕ → SetIdeal ℕ,
      (∀ s, Admissible (J s) ∧ Tall (J s) ∧ FSigma (J s) ∧ PositivePseudointersections (J s) ∧
        ∀ X, Positive (J s) X → ¬ PIdeal ((J s).localize (· ∈ X))) ∧
      ∀ s t,
        (AlmostSubset s t ↔ PcfProject.Ideal.Le (J s) (J t)) ∧
        (AlmostSubset s t ↔ KatetovBlass (J s) (J t)) ∧
        (AlmostSubset s t ↔ Katetov (J s) (J t)) := by
  refine ⟨ideal,fun s => ?_,comparisons⟩
  obtain ⟨ad,tall,fs⟩ := properties s
  exact ⟨ad,tall,fs,fs.positivePseudointersections,fun _ => nowhere s⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
