import InfinitaryCombinatorics.MAD.ChainLayers
import InfinitaryCombinatorics.MAD.LayerLocus

/-!
# Uniform disjoint refinement inside the Stone–Čech remainder

Choose the functions before the system of closed Gδ sets. The new layers
can be empty. They preserve every positive selection problem separately
for each original answer, without asserting that they cover every point.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal FreeUltra Invariants Cardinal

variable {X : Type} [LinearOrder X] [WellFoundedLT X]
variable {D : ℕ → Set ℕ} {f : X → ℕ → ℕ}

omit [WellFoundedLT X] in
/-- Passing to a layer preserves membership in the parent locus pointwise. -/
theorem cut_layer_subset (dec : Antitone D) (f : X → ℕ → ℕ) (i : X) :
    layerLocus (fun j => chainCut D (f j)) i ⊆ shadow (chainCut D (f i)) ∧
    shadow (chainCut D (f i)) ⊆ chainLocus D :=
  ⟨sdiff_subset,shadow_subset_chainLocus.mpr (chainCut_small dec _)⟩

/-- All inverse images of the layers are tested with the same ideal and map. -/
theorem ADMod.select_shadow_layer {J : SetIdeal ℕ} {A : Set (Set ℕ)} {p : ℕ → ℕ}
    (ha : ADMod J A) (hj : Admissible J) (fs : FSigma J) (hp : FiniteToOne p)
    (dec : Antitone D) (unb : ∀ g : ℕ → ℕ, ∃ i, {n | g n < f i n}.Infinite)
    (count : ∀ i : X, (Iio i).Countable) (Y : Set ℕ) :
    (∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ shadow (p '' Z) ⊆ chainLocus D) ↔
      ∃ i, ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧
        shadow (p '' Z) ⊆ layerLocus (fun j => chainCut D (f j)) i := by
  simp only [shadow_subset_chainLocus, shadow_subset_layerLocus]
  exact ha.detect_chain_layer hj fs hp dec f unb count Y

/-- The map, domain, base ideal and old family are quantified only
after the new chains have been chosen. -/
theorem uniform_chain_refinement (hb : boundingNumber = ℵ₁) :
    ∃ f : boundingNumber.ord.ToType → ℕ → ℕ,
      (∀ D : ℕ → Set ℕ, ∀ i j, i < j → AlmostSubset (chainCut D (f i)) (chainCut D (f j))) ∧
      ∀ (ι : Type) (D : ι → ℕ → Set ℕ), (∀ a, Antitone (D a)) →
        OrthogonalIdeals (fun a => chainPIdeal (D a)) →
      ∃ B : ι × boundingNumber.ord.ToType → ℕ → Set ℕ,
        (∀ z, Antitone (B z)) ∧ OrthogonalIdeals (fun z => chainPIdeal (B z)) ∧
        (∀ a i, chainLocus (B (a,i)) = layerLocus (fun j => chainCut (D a) (f j)) i) ∧
        (∀ a i, chainLocus (B (a,i)) ⊆ shadow (chainCut (D a) (f i)) ∧
          shadow (chainCut (D a) (f i)) ⊆ chainLocus (D a)) ∧
        ∀ (J : SetIdeal ℕ) (A : Set (Set ℕ)), ADMod J A → Admissible J → FSigma J →
          ∀ p : ℕ → ℕ, FiniteToOne p → ∀ (Y : Set ℕ) a,
          (∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ (chainPIdeal (D a)).Small (· ∈ p '' Z)) ↔
            ∃ i, ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧
              (chainPIdeal (B (a,i))).Small (· ∈ p '' Z) := by
  obtain ⟨f,_,strict,unb⟩ := increasing_unbounded_family
  refine ⟨f,fun D i j lt => chainCut_almost_mono D (strict i j lt),?_⟩
  intro ι D dec orth
  let C (a : ι) (i : boundingNumber.ord.ToType) := chainCut (D a) (f i)
  choose B decreasing test loc using fun z : ι × boundingNumber.ord.ToType =>
    followsLayer_chainLocus (C z.1) z.2 (countable_before_bounding hb z.2)
  have sub (z : ι × boundingNumber.ord.ToType) : chainLocus (B z) ⊆ chainLocus (D z.1) := by
    rw [loc z]
    have pair := cut_layer_subset (dec z.1) f z.2
    exact pair.1.trans pair.2
  refine ⟨B,decreasing,?_,fun a i => loc (a,i),?_,?_⟩
  · apply (orthogonalIdeals_chainPIdeal_iff B).mpr
    rintro ⟨a,i⟩ ⟨b,j⟩ ne
    by_cases eq : a = b
    · subst b
      rw [loc,loc]
      exact layerLocus_disjoint (C a) (show i ≠ j from fun e => ne (by rw [e]))
    exact (((orthogonalIdeals_chainPIdeal_iff D).mp orth) eq).mono (sub (a,i)) (sub (b,j))
  · intro a i
    rw [loc]
    exact cut_layer_subset (dec a) f i
  intro J A ha hj fs p hp Y a
  rw [ha.detect_chain_layer hj fs hp (dec a) f unb (countable_before_bounding hb) Y]
  exact exists_congr fun i => exists_congr fun Z =>
    and_congr_right fun _ => and_congr_right fun _ => test (a,i) (p '' Z)

end InfinitaryCombinatorics.MADTheory
