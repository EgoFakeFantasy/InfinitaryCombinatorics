import InfinitaryCombinatorics.PCF.SpectralTerminalRanks

/-!
# Numerical consequences of terminal width

The bound tests terminal signatures before any choice of
subfamily or assignment of common budgets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- No count needs to be assumed away from the fixed frontier. -/
theorem terminal_frontier_of_wide
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (wide : lift.{u+1} μ < #{ν // TerminalRank a μ ν}) :
    μ ∈ FixedFrontier a := by
  obtain ⟨⟨ν,h⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt wide).ne'
  have hm := h.choose_spec.1
  refine ⟨hm,?_,fun _ lt => h.limit hr lt⟩
  rcases (le_aleph_ord μ).eq_or_lt with eq|gt
  · exact eq.symm
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hm.aleph0_le
  have lt := lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt gt))
  have hw : ℵ₀ ≤ α.card :=
    (Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr ((hα.symm ▸ hm : (ℵ_ α).IsSingular).isSuccLimit_of_aleph))).trans
      (Ordinal.cof_le_card _)
  obtain ⟨D,c,hd,hc,hg,_,hint,all⟩ := full_aleph_interval hα hw
  have cp (i) := hd.trans_lt (hg i)
  have sub (θ) (ht : TerminalRank a μ θ) :=
    ht.window hr hp hi lt hc cp (fun ρ p => all _ p.1)
  have lo : lift.{u+1} μ < #{θ // Possible c θ} :=
    wide.trans_le (mk_le_of_injective (f := fun x : {θ // TerminalRank a μ θ} =>
      (⟨x.val,sub _ x.property⟩ : {θ // Possible c θ}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {θ // Possible c θ} → _) e)))
  have hs := hm.isSuccLimit
  have low := hs.succ_lt (hs.succ_lt (hs.succ_lt (hs.succ_lt (hd.trans_lt lt))))
  exact False.elim <| lo.not_ge ((hint.spectrum_size_lt hc cp).trans (lift_lt.mpr low)).le

/-- The level is witnessed already at ordinary width with the
full cofinality completeness demand. -/
theorem TerminalRank.gamma (h : TerminalRank a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    GammaRepresentable μ (Order.succ μ.ord.cof) μ.ord.cof ν := by
  obtain ⟨S,hm,lt,_,_,bound,aboveS⟩ := id h
  have only := fun θ p n => (bound θ p n).le
  obtain ⟨D,c,sz,hc,above⟩ := singular_factors hm
  have step (i : D) := aboveS _ (hc.below i)
  choose b l u p using step
  have hb : Factors b μ := by
    refine ⟨fun i => ((possible_restrict_iff hr S).mpr (p i)).1,u,?_⟩
    intro θ low
    obtain ⟨i,t⟩ := hc.tend θ low
    exact ⟨i,fun j hj => (t j hj).trans (l j)⟩
  have pos := aleph0_pos.trans_le hm.aleph0_le
  let J := boundedTags b pos
  have tails (θ) (low : θ < μ) : J.Eventually fun i => θ < b i :=
    ⟨θ,low,fun _ t => le_of_not_gt t⟩
  have proper := hb.boundedTags_proper pos
  exact GammaRepresentable.of_product hm (Order.succ_le_of_lt hm.cof_ord_lt)
    (sz.trans_lt (Order.lt_succ _)) hb.regular u proper (boundedTags_complete pos le_rfl)
    tails (h.possible hr).1
    (remote_scale hr hp hm lt only p (fun i => (above i).trans (l i)) proper tails)

end InfinitaryCombinatorics.PCF
