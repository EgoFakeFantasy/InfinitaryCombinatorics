import InfinitaryCombinatorics.PCF.SlopeSeparation

/-!
# No frontier fits inside the first two square windows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

theorem SlopeFrontier.large_gap (z : SlopeFrontier k i t e a r τ χ)
    (hτ : τ ≤ omegaSquareStep (k t)) (p : FirstGapLadder k μ S i t a e c)
    (hg : StrictMono k) :
    omegaSquareStep (k i) < χ ∧ χ ≤ k t ∧
      ∀ j, omegaStep (k i) ≤ k j → χ ≤ k j := by
  have h : χ ≤ k t := z.gap.2.resolve_right (not_lt.mpr (z.bound.trans hτ))
  exact ⟨z.gap.1,h,fun j hj => h.trans (hg.monotone (p.first.2 hj))⟩

/-- A quantitative consequence, not an assumed bound in the main alternative. -/
theorem SlopeAlternative.of_small_gaps (z : SlopeAlternative k i t e a (c 0))
    (p : FirstGapLadder k μ S i t a e c) (hg : StrictMono k)
    (ht : k t ≤ omegaSquareStep (k i)) (hc : c 0 ≤ omegaSquareStep (k t)) :
    SeparatedSlopes k e a (c 0) (horizontalRow k 0 t) := by
  rcases z with h|⟨χ,h⟩|⟨χ,h⟩
  · exact h
  · exact ((h.large_gap hc p hg).1.not_ge ((h.large_gap hc p hg).2.1.trans ht)).elim
  have h' := h.large_gap (p.large.trans hc) p hg
  exact (h'.1.not_ge (h'.2.1.trans ht)).elim

theorem FirstGapLadder.endpoint_slopes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : c 0 = horizontalRow k 0 t) (hb : horizontalRow k 0 t < μ)
    (ht : k t ≤ omegaSquareStep (k i)) :
    SeparatedSlopes k e a (c 0) (c 0) := by
  have hc : c 0 ≤ omegaSquareStep (k t) := by
    rw [he]
    exact (Order.succ_le_of_lt (lt_omegaStep (omegaStep (k t)))).trans
      (le_ciSup (f := fun m : ℕ => omegaStep^[m] (k t)) Cardinal.bddAbove_of_small 2)
  have z := p.slopes h (p.block_of_endpoint h hb (Or.inl he))
  exact he.symm ▸ z.of_small_gaps p h.strict ht hc

end InfinitaryCombinatorics.PCF
