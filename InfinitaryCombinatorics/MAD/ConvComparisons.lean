import InfinitaryCombinatorics.MAD.ConvFinBW
import InfinitaryCombinatorics.MAD.ConvPIdeal
import InfinitaryCombinatorics.MAD.PositiveExhaustion
import InfinitaryCombinatorics.MAD.DensityLaflamme
import InfinitaryCombinatorics.MAD.DyadicDensity

/-!
# Comparing conv with P-ideals

The two directions have different tests. For an admissible P-ideal,
tallness excludes a reduction to conv, while positive convergence
excludes one in the reverse direction. These give incomparability for
tall summable ideals and a strict comparison for density zero.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory
open scoped NNReal ENNReal

variable {J : SetIdeal ℕ}

theorem PIdeal.incomparable_conv_iff (hp : PIdeal J) (hj : Admissible J) :
    (¬ Katetov J Conv.ideal ∧ ¬ Katetov Conv.ideal J) ↔ Tall J ∧ CantorFinBW J :=
  and_congr (hp.tall_iff_not_conv hj).symm (cantorFinBW_iff_not_conv hj).symm

theorem summable_incomparable_conv {w : ℕ → ℝ≥0}
    (hw : (∑' i, (w i : ℝ≥0∞)) = ∞) (ht : Tall (summableIdeal w)) :
    ¬ Katetov (summableIdeal w) Conv.ideal ∧ ¬ Katetov Conv.ideal (summableIdeal w) :=
  ((summable_pIdeal w).incomparable_conv_iff (summable_admissible w hw)).mpr
    ⟨ht,(summable_fsigma w).cantorFinBW ((summable_proper w).mpr hw)⟩

theorem densityZero_not_cantorFinBW : ¬ CantorFinBW densityZero :=
  fun h => h.not_densityZero Dyadic.admissible (Katetov.refl _)

theorem densityZero_not_pPlus : ¬ PositivePseudointersections densityZero :=
  fun h => densityZero_not_cantorFinBW
    ((positive_pseudointersections_hfinbw _ Dyadic.admissible h).cantorFinBW densityZero_proper)

theorem densityZero_not_fsigma : ¬ FSigma densityZero :=
  fun h => densityZero_not_pPlus h.positivePseudointersections

/-- The lower comparison has a bijective witness. The reverse fails
even when all functions are allowed. -/
theorem conv_strict_densityZero :
    CopyBelow Conv.ideal densityZero ∧ ¬ Katetov densityZero Conv.ideal :=
  ⟨copy_conv_of_not_cantorFinBW Dyadic.admissible densityZero_not_cantorFinBW,
    densityZero_pIdeal.not_katetov_conv Dyadic.admissible densityZero_tall⟩

/-- The same comparison holds on every positive restriction. -/
theorem conv_strict_densityZero_local {Q : Set ℕ} (hq : Positive densityZero Q) :
    CopyBelow Conv.ideal (densityZero.localize (· ∈ Q)) ∧
      ¬ Katetov (densityZero.localize (· ∈ Q)) Conv.ideal := by
  have adm : Admissible (densityZero.localize (· ∈ Q)) :=
    ⟨(densityZero.localize_isProper_iff Q.Mem).mpr hq,
      fun i => densityZero.subset_small (Dyadic.admissible.2 i) (fun _ h => h.1)⟩
  have hk := (kb_localize densityZero Q).katetov
  exact ⟨(conv_katetov_iff_copy adm).mp (conv_strict_densityZero.1.kb.katetov.trans hk),
    fun h => conv_strict_densityZero.2 (hk.trans h)⟩

end InfinitaryCombinatorics.SetIdeal
