import InfinitaryCombinatorics.MAD.ImageThinning
import InfinitaryCombinatorics.MAD.TraceObstruction

/-!
# Uniform fiber width on rows

If the widths were unbounded, choose a fiber at each threshold.
Finite-to-one ensures infinitely many values occur. On a component
subset of these values, the width bound for the entire preimage
restricts all occurrences to a finite initial segment.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

theorem bounded_fibers {ι : Type} {K : ι → SetIdeal ℕ} {p : ℕ → ℕ}
    {C : ℕ → Set ℕ} {W : Set ℕ} (hp : FiniteToOne p)
    (dense : ∀ D : Set ℕ, D.Infinite → ∃ E ⊆ D, E.Infinite ∧ E ∈ componentSets K)
    (small : ∀ s ∈ componentSets K, (blockWidth C).Small (· ∈ (p ⁻¹' s ∩ W : Set ℕ))) :
    ∃ r : ℕ, ∀ n v : ℕ, ((p ⁻¹' {v} ∩ W) ∩ C n : Set ℕ).encard ≤ r := by
  by_contra! bad
  choose n v wide using bad
  have inf : (range v).Infinite := by
    intro fin
    have pre := hp _ fin
    let k := (p ⁻¹' range v).ncard
    have sub : (p ⁻¹' {v k} ∩ W) ∩ C (n k) ⊆ p ⁻¹' range v := by
      intro x hx
      exact ⟨k,(show p x = v k from hx.1.1).symm⟩
    exact (wide k).not_ge ((encard_le_encard sub).trans_eq pre.cast_ncard_eq.symm)
  obtain ⟨E,sub,many,mem⟩ := dense (range v) inf
  obtain ⟨r,bound⟩ := small E mem
  apply many
  apply ((finite_Iio r).image v).subset
  intro y hy
  obtain ⟨k,rfl⟩ := sub hy
  have inside : (p ⁻¹' {v k} ∩ W) ∩ C (n k) ⊆ (p ⁻¹' E ∩ W) ∩ C (n k) :=
    inter_subset_inter (inter_subset_inter (preimage_mono (singleton_subset_iff.mpr hy))
      Subset.rfl) Subset.rfl
  have lt : (k : ENat) < r :=
    (wide k).trans_le ((encard_le_encard inside).trans (bound (n k)))
  exact ⟨k,Nat.cast_lt.mp lt,rfl⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
