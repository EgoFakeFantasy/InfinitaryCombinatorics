import InfinitaryCombinatorics.PCF.LadderOrdinaryValue

/-!
# A single countable screen preserving all low readings and detecting all high ones
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem StationRowLadder.regular_over (p : StationRowLadder k X i M v e c)
    (h : CutRowData k μ G C) (n : ℕ) : (c n).IsRegular ∧ k i < c n := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _
    (show J.IsProper from Ideal.finiteSet_isProper.pushforward _)
  have hcut : CutLaw X i U := ⟨hU,hu _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
    fun t ht => hu _ (p.finalSeg _ ht)⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hcut.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  let a (j) := horizontalRow k (v n j) j
  have hr (j) : (a j).IsRegular := rowArray_regular h.aleph (j,v n j)
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed hr hU
  exact ⟨unique_tcf a ht (p.stable U hU hu n) ▸ hν,
    hcut.lower h.continuous h.strict hl hs hr
      (fun j => base_lt_horizontalRow k (v n j) j) (p.stable U hU hu n)⟩

/-- Slotwise alternatives. Even the high slots are read on one
and the same Fréchet ladder, not on unrelated products. -/
def SquareReadings (L : Cardinal.{u}) (β c : ℕ → Cardinal.{u}) : Prop :=
  ∀ n, c n ≤ β n ∧ (c n = β n ∨ omegaSquareStep L < c n)

theorem SquareReadings.exact_at (hr : SquareReadings μ β c)
    (hl : β n ≤ omegaSquareStep μ) : c n = β n :=
  (hr n).2.resolve_right fun he => he.not_ge ((hr n).1.trans hl)

theorem SquareReadings.high_at (hr : SquareReadings μ β c)
    (hl : omegaSquareStep μ < β n) : omegaSquareStep μ < c n :=
  (hr n).2.elim (fun he => hl.trans_eq he.symm) id

end InfinitaryCombinatorics.PCF
