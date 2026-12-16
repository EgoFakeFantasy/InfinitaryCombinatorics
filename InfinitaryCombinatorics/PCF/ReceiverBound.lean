import InfinitaryCombinatorics.PCF.ReceiverRigidity

/-!
# Sharp landing through the omega-square of the actual receiver
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The smallness condition is relative to the first receiver,
not the original source station. -/
theorem ReachableHeights.square (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hσ : σ ≤ omegaSquareStep (k t)) : PersistentLanding k t a c σ Z := by
  have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
    ((Ordinal.cof_toType _).trans hd.cof_ord)
  have hb (m : ℕ) : omegaStep^[m] (k t) < μ := by
    induction m with
    | zero => exact h.below _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply (omegaStep_le ih h.singular).lt_of_ne
      intro heq
      have hc := omegaStep_cof_eq ((h.aleph t).trans (le_iterate_omegaStep (k t) m))
      rw [heq,hδ] at hc
      exact h.uncountable.ne' hc
  rcases r.rigidity p h hd he (hσ.trans (ciSup_le (fun m => (hb m).le))) with hx|⟨q,hq⟩
  · exact hx
  exact (hq.accumulation.smaller.not_ge (hσ.trans hq.jump)).elim

theorem PersistentLanding.receiver (w : PersistentLanding k t a c σ Z)
    (hz : IsCofinal Z) : ∃ s ≥ t, σ = horizontalRow k 0 s := by
  obtain ⟨b,hb⟩ := w
  obtain ⟨n,hn,hn'⟩ := hz b
  obtain ⟨s,hs,_,he⟩ := hb n hn' hn
  exact ⟨s,hs,he.symm⟩

end InfinitaryCombinatorics.PCF
