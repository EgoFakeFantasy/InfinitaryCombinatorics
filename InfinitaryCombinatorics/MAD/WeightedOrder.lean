import InfinitaryCombinatorics.MAD.WeightedPaste
import InfinitaryCombinatorics.Filters.SummableSpectrum

/-!
# One pair of families for all comparisons

For the ordering argument, the low generators need only be small in the
intermediate band. The high family is arbitrary. Bounding it in the
upper band puts all the extensions in a common strict interval.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set MADTheory

noncomputable def family (A B : Set (Set ℕ)) (s : Set ℕ) :=
  pasteMod (ideal ∅) (ideal univ) A B (region s)

noncomputable def extension (A B : Set (Set ℕ)) (s : Set ℕ) :=
  generatedMod (ideal s) (family A B s)

variable {A B : Set (Set ℕ)} {s t : Set ℕ}

theorem generated_pasted (A B : Set (Set ℕ)) (s : Set ℕ) :
    Pasted (generatedMod (ideal ∅) A) (generatedMod (ideal univ) B)
      (extension A B s) (region s) :=
  (pasted s).generated A B

theorem low_le_high (small : SmallFamily middle A) (B : Set (Set ℕ)) :
    PcfProject.Ideal.Le (generatedMod (ideal ∅) A) (generatedMod (ideal univ) B) := by
  have lo := generatedMod_le_iff.mpr ⟨le_middle,small⟩
  exact fun _ h => le_generatedMod _ _ _ (middle_le _ (lo _ h))

theorem region_bound (small : SmallFamily middle A) (B : Set (Set ℕ)) (t : Set ℕ) :
    PcfProject.Ideal.Le (extension A B t) (middle.localize (· ∈ region t)) := by
  intro S h
  have h' := (extension A B t).subset_small h
    (show ∀ i, i ∈ {x | S x} ∩ region t → S i from fun _ m => m.1)
  have hl := ((generated_pasted A B t).left _ inter_subset_right).mpr h'
  exact generatedMod_le_iff.mpr ⟨le_middle,small⟩ _ hl

theorem extension_mono (small : SmallFamily middle A) (B : Set (Set ℕ))
    (sub : AlmostSubset s t) :
    PcfProject.Ideal.Le (extension A B s) (extension A B t) :=
  (generated_pasted A B s).le (generated_pasted A B t) (low_le_high small B)
    (le_generatedMod _ _ _ ((properties ∅).1.finite_small (finite_region_diff sub)))

/-- The lower code alone reads the order of the enlarged targets. -/
theorem base_test (small : SmallFamily middle A) (B : Set (Set ℕ)) (s t : Set ℕ) :
    Katetov (ideal s) (extension A B t) ↔ AlmostSubset s t :=
  ⟨reflect_on_region (region_bound small B t),fun sub =>
    (KatetovBlass.of_le (le_of_almostSubset sub)).katetov.trans
      (KatetovBlass.of_le (le_generatedMod _ _)).katetov⟩

theorem extension_comparisons (small : SmallFamily middle A) (B : Set (Set ℕ)) (s t : Set ℕ) :
    (AlmostSubset s t ↔ PcfProject.Ideal.Le (extension A B s) (extension A B t)) ∧
    (AlmostSubset s t ↔ KatetovBlass (extension A B s) (extension A B t)) ∧
    (AlmostSubset s t ↔ Katetov (extension A B s) (extension A B t)) := by
  have back (h : Katetov (extension A B s) (extension A B t)) : AlmostSubset s t :=
    (base_test small B s t).mp ((KatetovBlass.of_le (le_generatedMod _ _)).katetov.trans h)
  have kb (h : AlmostSubset s t) := KatetovBlass.of_le (extension_mono small B h)
  exact ⟨⟨extension_mono small B,fun h => back (KatetovBlass.of_le h).katetov⟩,
    ⟨kb,fun h => back h.katetov⟩,⟨fun h => (kb h).katetov,back⟩⟩

theorem extension_above (A B : Set (Set ℕ)) (s : Set ℕ) :
    PcfProject.Ideal.Le (ideal ∅) (extension A B s) :=
  fun _ hs => le_generatedMod _ _ _ (le_of_almostSubset (almostSubset_of_subset (empty_subset s)) _ hs)

theorem extension_below (lo : SmallFamily middle A) (hi : SmallFamily ceilingWidth B)
    (s : Set ℕ) : PcfProject.Ideal.Le (extension A B s) ceilingWidth := by
  have upper := ((generated_pasted A B s).between (low_le_high lo B)).2
  exact fun _ hs => generatedMod_le_iff.mpr ⟨le_ceiling,hi⟩ _ (upper _ hs)

theorem extension_proper (lo : SmallFamily middle A) (hi : SmallFamily ceilingWidth B)
    (s : Set ℕ) : (extension A B s).IsProper :=
  fun hs => ceiling_proper (extension_below lo hi s _ hs)

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
