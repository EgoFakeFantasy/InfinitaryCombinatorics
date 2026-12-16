import InfinitaryCombinatorics.PCF.LaterRelayLaw

/-!
# Values read over an admitted raw array relative to its actual terminal marginal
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
/-- A variable height, arbitrary multiplicities and a proper ideal.
Every admitted second coordinate is large enough for its own first
coordinate, or selects the terminal row. -/
structure CarrierLaw (Y : Set (Point δ)) (z : Point δ → ℕ) (j : Point δ)
    (K : Ideal I) (r : I → Point δ × ℕ) : Prop extends StripeLaw Y 0 j K r where
  admitted : K.Eventually fun l => (r l).2 = 0 ∨ z (r l).1 < (r l).2

theorem RawRowCarrier.marginal (p : RawRowCarrier k G Q P x Y z)
    (h : CutRowData k μ G C) (hI : ∀ t, #I < rowArray k t)
    (w : CarrierLaw Y z j K r)
    (ht : HasTrueCofinality (frame (fun l => horizontalRow k 0 (r l).1) K) (length τ))
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    ν ≤ τ ∧ ν ∉ P := by
  have hr := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv
  have hu := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper
      (fun l => ((r l).1,0))).mp ht
  have hs := K.eventually_and w.sites w.admitted
  constructor
  · apply le_of_not_gt
    intro hn
    apply w.proper.not_eventually_of_forall_not _
      (K.eventually_and hs (K.eventually_and hu.1 (hr.2 τ hn)))
    intro l hl
    exact hl.2.2 (h.system.transitive τ ((r l).1,0) hl.2.1 (p.rows _ hl.1.1.1 _ hl.1.2).1)
  intro hn
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and hs hr.1)
  intro l hl
  exact (p.rows _ hl.1.1.1 _ hl.1.2).2 ν hn hl.2

end InfinitaryCombinatorics.PCF
