import InfinitaryCombinatorics.PCF.RawArrayFloor

/-!
# The strict mixed-row lower bound simultaneously at the cut and earlier stations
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
/-- Include i itself separately: the local club lives strictly below i. -/
def StripeStation (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) (j : Point δ) : Prop :=
  j = i ∨ j ∈ cutSlice C i D

theorem FrozenTrace.propagate (f : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hj : StripeStation C i D j) (n : ℕ) : G (horizontalRow k n j) ⊆ G (horizontalRow k n i) := by
  rcases hj with rfl|hh
  · exact Subset.rfl
  exact h.system.transitive _ (j,n) (f.read j hh n)

theorem RawCutStripe.above (p : RawCutStripe k G i X d) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hj : StripeStation C i D j)
    (hI : ∀ z, #I < rowArray k z) (hx : j ∈ StrictLimitPoints X)
    (w : StripeLaw X d j K r) (ht : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν := by
  by_contra! hn
  have hr := true_length_regular (fun l => rowArray_regular h.aleph (r l)) w.proper ht
  obtain ⟨m,hm⟩ := h.middle_row hr (w.lower h hI hx ht) hn
  have hu := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp ht).1
  rw [hm] at hu
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and w.sites hu)
  intro l hl
  exact (p.pairs h hl.1.1 hl.1.2.2).2 m (f.propagate h hj m hl.2)

end InfinitaryCombinatorics.PCF
