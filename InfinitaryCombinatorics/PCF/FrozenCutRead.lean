import InfinitaryCombinatorics.PCF.LocalRowClub

/-!
# All tail laws on the same trace read the exact row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
theorem FrozenTrace.canonical (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hU : CutLaw (cutSlice C i D) i U) (n : ℕ) :
    HasTrueCofinality (frame (horizontalRow k n) U) (length (horizontalRow k n i)) := by
  have hr (j) : (horizontalRow k n j).IsRegular := rowArray_regular h.aleph (j,n)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hU.ultra
  have hm := h.lower p.uncountable (hU.enlarge fun _ hj => hj.1) n ht
  have ht' := (readout_tcf_iff (fun j => (j,n)) (rowArray_regular h.aleph)
    (PeakReadings.point_size h.aleph h.size) hU.ultra ν).mpr ht
  have hv : ν ≤ horizontalRow k n i := h.system.tcf_le_of_mem
    (hU.ultra.pushforward (fun j => (j,n))) ht'
    (U.eventually_mono hU.sites fun _ hj => p.read _ hj.1 n)
  exact le_antisymm hv hm ▸ ht

/-- A generator containing cofinally many actual pairs in a fixed row
contains the cut pair itself. -/
theorem FrozenTrace.reflect_pair (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hx : i ∈ StrictLimitPoints {j ∈ cutSlice C i D | (j,n) ∈ G ν}) :
    (i,n) ∈ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hx
  let r := fun j : Point δ => (j,n)
  have ht := p.canonical h (hU.enlarge fun _ hj => hj.1) n
  rw [← h.system.closed ν]
  refine ⟨U.pushforward r,hU.ultra.pushforward r,?_,?_⟩
  · exact fun hs => ((hU.ultra.pushforward r).small_iff_not_eventually _).mp hs
      (U.eventually_mono hU.sites fun _ hj => hj.1.2)
  exact (readout_tcf_iff r (rowArray_regular h.aleph)
    (PeakReadings.point_size h.aleph h.size) hU.ultra _).mpr ht

end InfinitaryCombinatorics.PCF
