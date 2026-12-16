import InfinitaryCombinatorics.PCF.RawCutBounds

/-!
# Actual upper and lower readings for arbitrary product laws on the stripe
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
theorem RawCutStripe.interval (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E)
    (hj : StripeStation C i D j) (ht : j ∈ T) (hx : j ∈ StrictLimitPoints X)
    (hI : ∀ z, #I < rowArray k z) (w : StripeLaw X d j K r)
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν ∧ ν ≤ b j := by
  refine ⟨p.above h f hj hI hx w hv,le_of_not_gt fun hn => ?_⟩
  have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv).2 (b j) hn
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and w.sites ha)
  intro l hl
  exact hl.2 (h.system.transitive (b j) ((r l).1,0)
    ((q.table.active j (q.active ht)).cover _ (hX hl.1.1) hl.1.2.1)
    (p.pairs h hl.1.1 hl.1.2.2).1)

/-- In particular all selectors, on each initially given ultrafilter,
have actual regular readings in this interval. -/
theorem RawCutStripe.select (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E)
    (hj : StripeStation C i D j) (ht : j ∈ T)
    (hU : CutLaw X j U) {v : Point δ → ℕ} (hv : ∀ l ∈ X, v l = 0 ∨ d < v l) :
    ∃ ν, ν.IsRegular ∧ horizontalRow k 0 j < ν ∧ ν ≤ b j ∧
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) l) U) (length ν) := by
  obtain ⟨ν,hν,hv'⟩ := ultra_tcf_indexed
    (a := fun l => horizontalRow k (v l) l) (fun l => rowArray_regular h.aleph (l,v l)) hU.ultra
  have hy := p.interval q h f hX hj ht hU.strict_limit
    (PeakReadings.point_size h.aleph h.size) (hU.stripe hv) hv'
  exact ⟨ν,hν,hy.1,hy.2,hv'⟩

end InfinitaryCombinatorics.PCF
