import InfinitaryCombinatorics.MAD.WeightPasting
import InfinitaryCombinatorics.MAD.WeightedOrder
import InfinitaryCombinatorics.MAD.WeightSpectra

/-!
# The weighted spectrum survives maximal extensions

Choose two source families once. For each set of rows, take their
positive traces on complementary regions. The resulting family is
maximal of size continuum modulo its own coded Fσ ideal. Even the
unextended Fσ codes distinguish the enlarged ideals by Katětov tests.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
open Set Cardinal Invariants MADTheory

/-- The two size requirements are separated. The entire family has
size continuum while each generator is small for its assigned bound. -/
structure Realization (A B : Set (Set ℕ)) : Prop where
  low : SmallFamily middle A
  high : SmallFamily ceilingWidth B
  maximal : ∀ s, MaximalMod (ideal s) (family A B s)
  card : ∀ s, #(family A B s) = 𝔠

theorem maximal_spectrum : ∃ A B, Realization A B := by
  obtain ⟨A,B,ma,mb,lo,hi,card⟩ := exists_pasted_families
  exact ⟨A,B,lo,hi,fun s => (pasted s).maximal ma mb,card⟩

/-- In this version even the intersections of distinct generators are
finite. Complete separability is measured modulo the coded ideal. -/
theorem complete_spectrum (pc : pseudoIntersectionNumber = 𝔠) :
    ∃ A B, Realization A B ∧ ∀ s, ADFamily (family A B s) ∧
      CompletelySeparableMod (ideal s) (family A B s) := by
  obtain ⟨A,a,ca,lo⟩ := dense_low.exists_ordinary_completelySeparableMod
    (properties ∅).1 (properties ∅).2.2 pc
  obtain ⟨B,b,cb,hi⟩ := dense_high.exists_ordinary_completelySeparableMod
    (properties univ).1 (properties univ).2.2 pc
  have full (s) : CompletelySeparableMod (ideal s) (family A B s) :=
    (pasted s).complete ca cb (extension_proper lo hi s)
  exact ⟨A,B,⟨lo,hi,fun s => (full s).2.1,fun s => (full s).card (properties s).1⟩,
    fun s => ⟨pasteMod_ordinary (properties ∅).1 (properties univ).1 a b _,full s⟩⟩

namespace Realization
variable {A B : Set (Set ℕ)} (h : Realization A B)
include h

theorem regularity (s : Set ℕ) :
    Admissible (extension A B s) ∧ Tall (extension A B s) ∧
    PositivePseudointersections (extension A B s) ∧
    ∀ X, Positive (extension A B s) X → ¬ PIdeal ((extension A B s).localize (· ∈ X)) := by
  obtain ⟨ad,tall,_⟩ := properties s
  have ha := (h.maximal s).1
  refine ⟨generatedMod_admissible ad (extension_proper h.low h.high s),?_,
    ha.weighted_pPlus (pos s) ad.1,fun _ => ha.weighted_not_pIdeal fin dis (pos s)⟩
  intro X inf
  obtain ⟨Y,sub,yi,sm⟩ := tall X inf
  exact ⟨Y,sub,yi,le_generatedMod _ _ _ sm⟩

theorem interval (s : Set ℕ) :
    KatetovBlass (summableIdeal lowerRate) (extension A B s) ∧
    ¬ Katetov (extension A B s) (summableIdeal lowerRate) ∧
    KatetovBlass (extension A B s) (summableIdeal upperRate) ∧
    ¬ Katetov (summableIdeal upperRate) (extension A B s) :=
  envelope _ (extension_above A B s) (extension_below h.low h.high s)

theorem orders (s t : Set ℕ) :
    (AlmostSubset s t ↔ PcfProject.Ideal.Le (extension A B s) (extension A B t)) ∧
    (AlmostSubset s t ↔ KatetovBlass (extension A B s) (extension A B t)) ∧
    (AlmostSubset s t ↔ Katetov (extension A B s) (extension A B t)) ∧
    (AlmostSubset s t ↔ Katetov (ideal s) (extension A B t)) := by
  obtain ⟨inc,kb,k⟩ := extension_comparisons h.low B s t
  exact ⟨inc,kb,k,(base_test h.low B s t).symm⟩

theorem antichain :
    ∃ F ⊆ range (extension A B), #F = 𝔠 ∧ IsAntichain Katetov F :=
  antichain_of_reflection _ fun s t => (h.orders s t).2.2.1.mpr

end Realization
end InfinitaryCombinatorics.SetIdeal.weightedWidth.Spectrum
