import InfinitaryCombinatorics.PCF.LateCutKernel

/-!
# At an outer difference cut the original-source sum cannot remain high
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
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
theorem LateCutKernel.sum (v : LateCutKernel k E T a W) (w : CutLaw T i U) :
    CutLaw E i (U.fubini W) := by
  refine ⟨w.ultra.fubini W v.ultra,(Ideal.fubini_eventually_iff _ _ _).mpr ?_,?_⟩
  · apply U.eventually_mono w.sites
    intro j hj
    exact (W j).eventually_mono (v.actual j hj.1).1.sites
      fun z ht => ⟨ht.1,(show z < j from ht.2).trans (show j < i from hj.2)⟩
  intro l hl
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  exact U.eventually_mono (U.eventually_and w.sites (w.finalSeg _ hl))
    fun j hj => (v.actual j hj.1.1).1.finalSeg _ hj.2

theorem CutRowData.short_unbounded (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular)
    (w : CutLaw E i U) (hi : Order.cof (Iio i) = ℵ₀)
    (hn : i ∉ lateFront k E) (m : ℕ) :
    ∃ n ≥ m, ∃ r ≥ n, HasTrueCofinality (frame (horizontalRow k (n+1)) U)
      (length (finStep (k i) (r+1))) := by
  by_contra hno
  apply hn
  apply lateFront.mem_iff.mpr
  refine ⟨U,max d (m+1),w,hi,(h.full_iff q hd (le_max_left _ _)
    (Nat.zero_lt_succ m |>.trans_le (le_max_right _ _)) w).mpr ?_⟩
  intro n hle
  have hm : m < n := (le_max_right _ _).trans hle
  obtain ⟨ν,_,ht⟩ := (h.reading (n+1)).realize w.ultra
  apply (h.jump_hat_iff q hd w (Nat.zero_lt_of_lt hm) ht).mp
  by_contra! hl
  obtain ⟨r,hr,rfl⟩ := h.short_level q hd w ht hl
  exact hno ⟨n,hm.le,r,hr,ht⟩

end InfinitaryCombinatorics.PCF
