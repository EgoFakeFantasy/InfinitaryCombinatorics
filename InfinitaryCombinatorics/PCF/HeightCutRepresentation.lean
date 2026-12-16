import InfinitaryCombinatorics.PCF.DirectedHeightCut

/-!
# Representing the prescribed reading at its own directed cut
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

/-- The representation is restricted from this very law to the
sites strictly below its limit, preserving both the tails and ν. -/
theorem DirectedHeightCut.accumulation (r : DirectedHeightCut c L χ)
    (hl : FreeHeights L) (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (ht : HasTrueCofinality
      (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    ReceiverAccumulation c ν χ univ := by
  let b (n : ULift.{u} ℕ) := c (n.down+1)
  have hr : ∀ n, (b n).IsRegular := p.late_regular h
  have hp : ∀ n, #(ULift.{u} ℕ) < b n := p.late_width h
  have hv := true_length_regular hr hl.ultra.1 ht
  have hf : FactorLimit b χ := by
    refine ⟨aleph0_pos.trans_le ((h.aleph t).trans (r.base hl p).le),fun ξ hξ => ?_⟩
    obtain ⟨n,hn,_⟩ := r.slice hl ξ hξ 0
    exact ⟨⟨n⟩,hn.2⟩
  have hm := hf.singular hr hp
  have hsize : #(ULift.{u} ℕ) = ℵ₀ := by simp
  have hc : χ.ord.cof = ℵ₀ := le_antisymm (hf.cof_le.trans_eq hsize)
    (isRegular_cof (isSuccLimit_ord hm.aleph0_le)).aleph0_le
  let T := {n | b n < χ}
  let K := L.restrictAlong (Subtype.val : T → ULift.{u} ℕ)
  have hk : K.IsProper := by
    intro hh
    exact (hl.ultra.small_iff_not_eventually T).mp
      (L.subset_small hh fun n hn => ⟨⟨n,hn⟩,rfl,trivial⟩) r.below
  obtain ⟨s⟩ := strict_scale_of_tcf hr ht hv
  obtain ⟨w⟩ := strict_restrict hr s T
  have hg : GammaRepresentable χ (Order.succ ℵ₀) ℵ₀ ν := by
    refine GammaRepresentable.of_product hm
      (Order.succ_le_iff.mpr (hsize.symm.trans_lt (hf.size hp).2))
      (Order.lt_succ_iff.mpr ((mk_set_le T).trans_eq hsize))
      (fun n : T => hr n.val) (fun n => n.property) hk (complete_aleph0 _) ?_
      hv (tcf_of_scale _ hv (w.toScale hk))
    intro ξ hξ
    apply L.subset_small (r.above ξ hξ)
    rintro _ ⟨n,rfl,hn⟩
    exact hn
  have hw := hg.represented
  refine ⟨hm,hc,Order.succ_le_iff.mp hw.bounds.1,hw,?_,r.slice hl⟩
  rw [pseudopower,hc]
  exact le_csSup (s := {ρ | Represented χ ℵ₀ ρ})
    ⟨χ ^ ℵ₀,fun _ hw' => (Represented.bounds hw').2⟩ hw

end InfinitaryCombinatorics.PCF
