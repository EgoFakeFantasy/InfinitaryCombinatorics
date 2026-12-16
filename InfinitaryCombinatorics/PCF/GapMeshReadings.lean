import InfinitaryCombinatorics.PCF.GapAxisThinning

/-!
# Reading the full two-axis ideal and every ultrafilter above it
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

theorem FirstGapLadder.escaping (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hW : W.IsUltrafilterDual) (he : (gapRectangle e a M N).Le W)
    (ht : HasTrueCofinality (frame (rowArray k) W) (length ν)) : k i < ν := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  have hv := true_length_regular hr hW.isProper ht
  obtain ⟨U,hU,_⟩ := p.toStationRowLadder.read (n := 0) (m := 0) (fun _ => rfl)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  by_contra! hn
  have hl' := hn.lt_of_ne (fun h' => hs.not_isRegular (h' ▸ hv))
  obtain ⟨j,hj,hj'⟩ := h.continuous i hl _ hl'
  obtain ⟨b,hb⟩ := ladder_test_tail (p.finalSeg _ hj)
  have hh : W.Eventually fun z => ν < rowArray k z := by
    apply he
    exact gapRectangle.eventual ⟨b,fun x _ hx y _ _ =>
      hj'.trans ((h.strict (hb _ hx)).trans (base_lt_horizontalRow k _ _))⟩
  have hm := ultra_generator hr hp (h.system.generates ν) hW ht
  exact hm (W.subset_small hh fun _ hz hn => hn.not_ge ((h.system.generates ν).le hr hz))

variable {l : ℕ → Cardinal.{u}}

theorem GapScreenMesh.bounds (z : GapScreenMesh k G i t a e (c 0) l M N)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hW : W.IsUltrafilterDual) (he : (gapRectangle e a M N).Le W)
    (ht : HasTrueCofinality (frame (rowArray k) W) (length ν)) :
    ν ≤ c 0 ∧ (omegaStep (k t) < ν ∨ omegaSquareStep (k i) < ν ∧ ν ∉ range l) := by
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph h.size
  have hv := true_length_regular hr hW.isProper ht
  refine ⟨h.system.tcf_le_of_mem hW ht (he _ z.upper),?_⟩
  rcases lt_or_ge (omegaStep (k t)) ν with hl|hl
  · exact Or.inl hl
  have hl' := hl.lt_of_ne (fun h' => (omegaStep_singular (h.aleph t)).not_isRegular (h' ▸ hv))
  have hm := ultra_generator hr hp (h.system.generates ν) hW ht
  have hn : ¬ (ν ∈ range (squareCode (k i)) ∨ ν ∈ range l) := fun hx =>
    hm (W.subset_small (he _ (z.lower ν hl' hx))
      (fun _ hx' hn' => hn' hx'))
  exact Or.inr ⟨lt_of_not_ge (fun h' => hn (Or.inl (show ∃ n, squareCode (k i) n = ν by
    obtain ⟨n,hn⟩ := squareCode_of_regular (h.aleph i) hv (p.escaping h hW he ht) h'
    exact ⟨n,hn.symm⟩))),fun h' => hn (Or.inr h')⟩

end InfinitaryCombinatorics.PCF
