import InfinitaryCombinatorics.PCF.BarrierValues

/-!
# The reverse staircase or a drop from the next block

Consecutive endpoints need not have distinct values. In the
second case, above each prescribed step all sufficiently late
steps have strictly smaller heights and strictly larger cofinalities.
Their own product realizes the successor of the ω-limit.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {κ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {K U : Ideal I} {N m : ℕ} {g : I → ℕ}

variable {W : Ideal I} {b c : ℕ → Cardinal.{u}} {p : ℕ → I → ℕ}

theorem BarrierValues.turn (h : BarrierValues k K W κ m p b c) (hk : ℵ₀ ≤ κ)
    (hw : pseudopower (omegaStep κ) = Order.succ (omegaStep κ)) :
    (∃ n, c n < omegaStep κ ∧ Order.succ (omegaStep κ) ≤ b n) ∨
    ((∀ n, b n < omegaStep κ) ∧
      (∀ n, ∃ l, ∀ j ≥ l, b n < b j ∧ W.Eventually fun i => p j i < p n i) ∧
      HasTrueCofinality (frame (fun l : ULift.{u} ℕ => b l.down)
        (SetIdeal.ofFilter Filter.atTop)) (length (Order.succ (omegaStep κ)))) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  have hb (n) : b n < omegaStep κ := by
    have he : b n ≠ omegaStep κ := fun hx =>
      (omegaStep_singular hk).2 (hx ▸ (h.labels n).1).cof_ord
    exact lt_of_le_of_ne (le_of_not_gt fun hh => hn ⟨n,
      (h.labels n).2.2.1.trans_lt (finStep_lt_omegaStep _ _),Order.succ_le_iff.mpr hh⟩) he
  have hl (n) : finStep κ (n+1) < b n :=
    ((finStep_strictMono κ).monotone
      (show n+1 ≤ m+1+n by omega)).trans_lt (h.labels n).2.2.2
  refine ⟨hb,?_,?_⟩
  · intro n
    obtain ⟨l,hh⟩ := below_omegaStep (hb n)
    refine ⟨l,fun j hj => ?_⟩
    have hx := hh.trans_le ((finStep_strictMono κ).monotone
      (show l+1 ≤ m+1+j by omega))
    exact ⟨hx.trans (h.labels j).2.2.2,h.separated hx.le⟩
  apply progressive_tcf_of_minimal_pp (a := fun l : ULift.{u} ℕ => b l.down)
    (omegaStep_singular hk) hw (fun i => (h.labels i.down).1)
    (fun i => by simpa only [mk_uLift,mk_nat,lift_aleph0] using
      hk.trans_lt ((lt_finStep_succ κ i.down).trans (hl i.down))) (fun i => hb i.down)
  · rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  intro ξ hξ
  obtain ⟨n,hn⟩ := below_omegaStep hξ
  exact tail_eventually_iff.mpr ⟨⟨n⟩,fun j hj =>
    (hn.trans_le ((finStep_strictMono κ).monotone (Nat.succ_le_succ hj))).trans (hl j.down)⟩

end InfinitaryCombinatorics.PCF
