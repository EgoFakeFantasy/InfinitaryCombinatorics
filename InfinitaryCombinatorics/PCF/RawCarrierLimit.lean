import InfinitaryCombinatorics.PCF.CofinalRawLaw

/-!
# A single exclusion screen bounds all selected products above the local terminal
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
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
/-- At the cut itself one does not need uncountable cofinality. -/
theorem RawRowCarrier.above (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C) (hI : ∀ t, #I < rowArray k t)
    (w : CarrierLaw Y z j K r) (hx : j ∈ StrictLimitPoints Y)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ)
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν := by
  by_contra! hn
  have hr := true_length_regular (fun l => rowArray_regular h.aleph (r l)) w.proper hv
  obtain ⟨n,he⟩ := h.middle_row hr (w.lower h hI hx hv) hn
  have hu := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv).1
  rw [he] at hu
  obtain ⟨γ,hγ,hsub⟩ := hp n
  apply w.proper.not_eventually_of_forall_not _
    (K.eventually_and (K.eventually_and w.sites w.admitted) hu)
  intro l hl
  exact (p.rows _ hl.1.1.1 _ hl.1.2).2 γ hγ (hsub hl.2)

theorem FrozenTrace.transfer_screen (f : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n i) ⊆ G γ)
    (hj : StripeStation C i D j) :
    ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ := by
  intro n
  obtain ⟨γ,hγ,hsub⟩ := hp n
  exact ⟨γ,hγ,(f.propagate h hj n).trans hsub⟩

end InfinitaryCombinatorics.PCF
