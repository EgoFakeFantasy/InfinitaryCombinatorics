import InfinitaryCombinatorics.PCF.LocalRowInputs

/-!
# Bounding both terminal and finite rows below a common cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
theorem CutRowData.below_cut (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hl : Order.IsSuccLimit i) (n : ℕ) (hj : j < i) :
    horizontalRow k n j < k i := by
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  cases n with
  | succ n => exact finStep_lt (h.strict hj) hs (n+1)
  | zero =>
    let a (m : ULift.{u} ℕ) := finStep (k j) m.down
    have hsup : (⨆ m, a m) < k i := iSup_lt_of_lt_cof_ord
      (by simpa only [mk_uLift,mk_nat,lift_aleph0,h.continuous.cof_eq_at h.strict hl] using hi)
      (fun m => finStep_lt (h.strict hj) hs m.down)
    exact hs.isSuccLimit.succ_lt (lt_of_le_of_lt (ciSup_le fun m =>
      le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up m)) hsup)

theorem CutRowData.lower (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hU : CutLaw C i U) (n : ℕ) (ht : HasTrueCofinality (frame (horizontalRow k n) U) (length ν)) :
    horizontalRow k n i ≤ ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hU.strict_limit)
  cases n with
  | zero =>
    exact hU.lower_terminal_of_uncountable h.singular h.uncountable h.large h.below
      h.continuous h.strict hU.strict_limit hi.ne' h.vertical h.rows ht
  | succ n =>
    exact hU.pure h.singular h.aleph h.below h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i)) h.rows n ht

end InfinitaryCombinatorics.PCF
