import InfinitaryCombinatorics.PCF.AddressHorizon

/-!
# Re-entry and cofinality of the actual address function on the unchanged law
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

structure ReentryLaw (k : Point δ → Cardinal.{u}) (t q : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (ν : Cardinal.{u}) (L : Ideal (ULift.{u} ℕ)) : Prop extends
    ReceiverReentry k t q a c ν univ where
  directed : DirectedHeightCut c L (k q)
  approach : ∀ j < q, L.Eventually fun n => ∃ s ≥ t, j < s ∧ s < q ∧
    c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < k q

theorem DirectedHeightCut.reenters (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (ha : ReceiverAccumulation c ν χ univ) (hy : χ < μ)
    (hc : ∀ ξ < χ, omegaStep ξ < χ) : ∃ q, ReentryLaw k t q a c ν L := by
  obtain ⟨l,hk⟩ := he χ hy
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨l,hk.le⟩
  have hq' : χ ≤ k q := hq
  have hbase := r.base hl p
  have ht := h.strict.lt_iff_lt.mp (hbase.trans_le hq')
  have hu (j : Point δ) (hj : j < q) :
      L.Eventually fun n => ∃ s ≥ t, j < s ∧ s < q ∧
        c (n.down+1) = finStep (k s) (a+n.down+1) ∧ omegaStep (k s) < χ := by
    apply L.eventually_mono (r.addresses p h hy hc j (lt_of_not_ge fun hn => hmin j hn hj))
    rintro n ⟨s,hs,hl',hs',hh⟩
    exact ⟨s,hs,hl',h.strict.lt_iff_lt.mp (hs'.trans_le hq'),hh⟩
  have hlim : Order.IsSuccLimit q := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    refine ⟨⟨_,ht⟩,fun j hj => ?_⟩
    by_contra hn
    apply hl.ultra.1.not_eventually_false
    apply L.eventually_mono (hu j hj)
    rintro _ ⟨s,_,hs,hs',_⟩
    exact hn ⟨s,trivial,hs,hs'⟩
  have hχ : χ = k q := by
    refine le_antisymm hq' (le_of_not_gt fun hn => ?_)
    obtain ⟨j,hj,hj'⟩ := h.continuous q hlim χ hn
    exact hmin j hj'.le hj
  have hstep (m : ℕ) : omegaStep^[m] (k t) < χ := by
    induction m with
    | zero => exact hbase
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hc _ ih
  subst χ
  refine ⟨q,⟨ht,hlim,(h.continuous.cof_eq_at h.strict hlim).symm.trans ha.countable,
    ciSup_le (fun m => (hstep m).le),hc,ha,?_⟩,r,hu⟩
  intro j hj b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (hu j hj))
    fun n h' => hn ⟨n.down,⟨trivial,h'.2⟩,h'.1⟩)

end InfinitaryCombinatorics.PCF
