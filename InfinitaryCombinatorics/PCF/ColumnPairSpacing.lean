import InfinitaryCombinatorics.PCF.ColumnRelativeSpectrum

/-!
# Earlier readings lie strictly below either later base, irrespective of which column was higher
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem TraceColumn.spacing (z : TraceColumn k E V₁ p)
    (w : NestedTrace k μ G E d) (h : CutRowData k μ G C)
    (hi : i ∈ StrictLimitPoints E) (hj : j ∈ StrictLimitPoints E) (hij : i < j) :
    p i < k j := by
  obtain ⟨t,ht,hit,htj⟩ := hj.2 i hij
  have u := z.active i hi
  have hu := terminal_le_of_mem h.aleph h.size h.system u.ultra (z.reads i)
    ((V₁ i).eventually_mono u.sites fun l hl =>
      w.nested t ht l hl.1 ((show l < i from hl.2).trans hit))
  obtain ⟨s,hs,hts,hsj⟩ := hj.2 t htj
  have hv := omegaStep_le (h.strict hts) (w.singular s hs)
  have hj' := h.continuous.singular h.strict
    (isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ _) hj))
    h.uncountable (h.large j)
  exact hu.trans_lt (hj'.isSuccLimit.succ_lt (hv.trans_lt (h.strict hsj)))

theorem TerminalColumnPair.cross_ne (z : TerminalColumnPair k μ G E T D d b p q)
    (h : CutRowData k μ G C) (hi : i ∈ D) (hj : j ∈ D) : p i ≠ q j := by
  obtain ⟨_,x⟩ := z.left_read
  obtain ⟨_,y⟩ := z.right_read
  rcases lt_trichotomy i j with hc|rfl|hc
  · exact ((x.spacing z.left h (z.limits hi).1 (z.limits hj).1 hc).trans
      ((base_lt_horizontalRow k 0 j).trans_le (y.lower z.right h (z.limits hj).2))).ne
  · exact z.apart _ hi
  exact ((y.spacing z.right h (z.limits hj).2 (z.limits hi).2 hc).trans
    ((base_lt_horizontalRow k 0 i).trans_le (x.lower z.left h (z.limits hi).1))).ne'

end InfinitaryCombinatorics.PCF
