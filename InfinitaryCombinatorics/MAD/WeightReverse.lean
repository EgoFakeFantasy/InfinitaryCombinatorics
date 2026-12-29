import InfinitaryCombinatorics.MAD.WeightExtremes
import InfinitaryCombinatorics.MAD.WeightedMaximalSpectrum

/-!
# Comparisons from the extended spectrum to its base

For the simultaneous realizations the sole possible reverse comparison
is attained. It goes from the least extended code to the greatest base
code, and is witnessed by inclusion.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set Cardinal MADTheory

namespace Realization
variable {A B : Set (Set ℕ)} (h : Realization A B)
include h

theorem reverse_orders (s t : Set ℕ) :
    (PcfProject.Ideal.Le (extension A B s) (ideal t) ↔ s.Finite ∧ (tᶜ).Finite) ∧
    (KatetovBlass (extension A B s) (ideal t) ↔ s.Finite ∧ (tᶜ).Finite) ∧
    (Katetov (extension A B s) (ideal t) ↔ s.Finite ∧ (tᶜ).Finite) := by
  have back : Katetov (extension A B s) (ideal t) → s.Finite ∧ (tᶜ).Finite :=
    generated_extremes (h.maximal s)
  have inc (good : s.Finite ∧ (tᶜ).Finite) :
      PcfProject.Ideal.Le (extension A B s) (ideal t) := by
    have low : AlmostSubset s ∅ := good.1.subset sdiff_subset
    have high : AlmostSubset univ t := good.2.subset fun _ m => m.2
    intro p hp
    have e := extension_mono h.low B low p hp
    have full : {i | p i} ⊆ region ∅ := by simp [region,cover]
    have a := ((generated_pasted A B ∅).left _ full).mpr e
    exact le_of_almostSubset high p (middle_le p (generatedMod_le_iff.mpr ⟨le_middle,h.low⟩ p a))
  exact ⟨⟨fun m => back (KatetovBlass.of_le m).katetov,inc⟩,
    ⟨fun m => back m.katetov,fun m => KatetovBlass.of_le (inc m)⟩,
    ⟨back,fun m => (KatetovBlass.of_le (inc m)).katetov⟩⟩

end Realization

/-- For existence, an arbitrary Katětov reduction from some maximal
extension is equivalent to inclusion for one with continuum many generators. -/
theorem exists_generated_reduction_iff (s t : Set ℕ) :
    ((∃ A, MaximalMod (ideal s) A ∧ Katetov (generatedMod (ideal s) A) (ideal t)) ↔
      s.Finite ∧ (tᶜ).Finite) ∧
    ((∃ A, MaximalMod (ideal s) A ∧ #A = 𝔠 ∧
      PcfProject.Ideal.Le (generatedMod (ideal s) A) (ideal t)) ↔
      s.Finite ∧ (tᶜ).Finite) := by
  obtain ⟨A,B,h⟩ := maximal_spectrum
  obtain ⟨inc,_,map⟩ := h.reverse_orders s t
  refine ⟨⟨?_,fun good => ⟨family A B s,h.maximal s,map.mpr good⟩⟩,
    ⟨?_,fun good => ⟨family A B s,h.maximal s,h.card s,inc.mpr good⟩⟩⟩
  · rintro ⟨_,ha,m⟩
    exact generated_extremes ha m
  rintro ⟨_,ha,_,le⟩
  exact generated_extremes ha (KatetovBlass.of_le le).katetov

end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
