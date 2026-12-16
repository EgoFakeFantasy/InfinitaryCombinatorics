import InfinitaryCombinatorics.PCF.CutProductGap

/-!
# Read a genuine ordinary pseudopower witness off the original station ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- The upper bound on the factors is needed only along the
ladder. Restrict to its range before applying the representation
theorem, without reindexing the entire ambient product. -/
theorem StationRowLadder.represented (p : StationRowLadder k X i M v e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hgap : ∀ j < i, omegaStep (k j) < k i) (n : ℕ) :
    Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i) := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have he : K.Eventually (range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _ hk
  have hcut : CutLaw X i U := ⟨hU,hu _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
    fun t ht => hu _ (p.finalSeg _ ht)⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hcut.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  let a (j) := horizontalRow k (v n j) j
  have hr (j) : (a j).IsRegular := rowArray_regular h.aleph (j,v n j)
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed hr hU
  have hv : (c n).IsRegular := unique_tcf a ht (p.stable U hU hu n) ▸ hν
  obtain ⟨hb,hb'⟩ := restrict_tcf hr hk hv (p.actual n) he
  have hw : #(range e) ≤ (k i).ord.cof := by
    rw [h.continuous.cof_eq_at h.strict hl,hi]
    exact le_aleph0_iff_set_countable.mpr (countable_range e)
  have hbelow (j : range e) : a j.val < k i := by
    obtain ⟨_,m,rfl⟩ := j
    exact h.below_at_gap hs hgap (p.sites m).2 _
  have hrep : GammaRepresentable (k i) (Order.succ (k i).ord.cof) ℵ₀ (c n) := by
    refine GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
      (Order.lt_succ_iff.mpr hw) (fun j : range e => hr j.val) hbelow
      hb (complete_aleph0 _) ?_ hv hb'
    intro ξ hξ
    obtain ⟨t,ht',hx⟩ := h.continuous i hl _ hξ
    change K.Small (fun l => ∃ j : range e, j.val = l ∧ ¬ ξ < a j.val)
    apply K.subset_small (p.finalSeg t ht')
    rintro _ ⟨j,rfl,hj⟩ hlt
    exact hj (hx.trans ((h.strict hlt).trans (base_lt_horizontalRow k _ _)))
  exact ⟨(gammaRepresentable_aleph0_iff hs hs.cof_ord_lt).mp hrep,
    hrep.le_pp.trans_eq (ppGammaStrict_cof hs)⟩

end InfinitaryCombinatorics.PCF
