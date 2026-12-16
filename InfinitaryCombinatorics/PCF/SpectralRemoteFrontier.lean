import InfinitaryCombinatorics.PCF.SpectralRemoteWindow

/-!
# Automatic width off the fixed frontier

All remote levels at a nonfixed singular threshold are counted on
the *same* short progressive interval.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- No count needs to be assumed away from the fixed frontier. -/
theorem remote_frontier_of_wide
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (sep : RankBound {θ | Possible a θ})
    (wide : lift.{u+1} μ < #{ν // RemoteLevel a μ ν}) :
    μ ∈ FixedFrontier a := by
  obtain ⟨⟨ν,h⟩⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt wide).ne'
  have hm := h.singular hr hp sep
  refine ⟨hm,?_,fun _ lt => h.limit hr hp lt⟩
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
  have sub (θ) (ht : RemoteLevel a μ θ) :=
    ht.window hr hp hi hm lt hc cp (fun ρ p => all _ p.1)
  have lo : lift.{u+1} μ < #{θ // Possible c θ} :=
    wide.trans_le (mk_le_of_injective (f := fun x : {θ // RemoteLevel a μ θ} =>
      (⟨x.val,sub _ x.property⟩ : {θ // Possible c θ}))
      (fun _ _ e => Subtype.ext (congrArg (Subtype.val : {θ // Possible c θ} → _) e)))
  have hs := hm.isSuccLimit
  have low := hs.succ_lt (hs.succ_lt (hs.succ_lt (hs.succ_lt (hd.trans_lt lt))))
  exact False.elim <| lo.not_ge ((hint.spectrum_size_lt hc cp).trans (lift_lt.mpr low)).le

end InfinitaryCombinatorics.PCF
