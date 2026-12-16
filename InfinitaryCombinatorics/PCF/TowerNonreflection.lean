import InfinitaryCombinatorics.PCF.TowerHeightBound

/-!
# Missing tower labels force local clubs of large prefix maxima
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- An omission at a cut of uncountable cofinality is never a
reflection point of the tower sites of height at most ω². In
particular all genuine self-addresses are excluded at once. -/
theorem RecurrentPrefixTower.missed_reflection (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T →
      omegaSquareStep (k j.val) < b j.val ∧ horizontalRow k 0 j.val < b j.val := by
  obtain ⟨D,hD,hhi⟩ := h.reflects_above NormalHeight.square hu hp hg hc hi (h.sharp _ ht hm)
  refine ⟨D,hD,fun j hj ht' => ⟨hhi j hj ht',?_⟩⟩
  have hle : omegaStep (omegaStep (k j.val)) ≤ omegaSquareStep (k j.val) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k j.val)) Cardinal.bddAbove_of_small 2
  exact ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (hhi j hj ht')

end InfinitaryCombinatorics.PCF
