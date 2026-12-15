import InfinitaryCombinatorics.PCF.SquareBlocks

/-!
# The limit of the actual missing-height labels

The labels are indexed by the cofinality of the missing cut, not
by the cofinality of all height graphs. Their limit below the cap
forces that index to be countable.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem height_labels_in_blocks {b : Point θ → Cardinal.{u}}
    (hθ : θ.IsRegular) (ht : τ.IsRegular) (hk : ℵ₀ ≤ χ)
    (hb : StrictMono b) (hl : ∀ t, χ < b t) (hu : ∀ t, b t < τ)
    (hr : ∀ t, (b t).IsRegular) {m : ℕ} (hm : τ ≤ omegaStep^[m] χ) :
    ∃ l < m, ∃ ξ, ξ = omegaStep^[l+1] χ ∧ ξ.IsSingular ∧ χ < ξ ∧
      ξ < τ ∧ ξ.ord.cof = θ ∧ θ = ℵ₀ ∧ Factors b ξ := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  let ξ := ⨆ t, b t
  have hlt (t) : b t < ξ := by
    obtain ⟨s,hs⟩ := exists_gt t
    exact (hb hs).trans_le (le_ciSup Cardinal.bddAbove_of_small s)
  have he (ρ) (hρ : ρ < ξ) : ∃ t, ρ < b t := by
    by_contra! hn
    exact hρ.not_ge (ciSup_le hn)
  have hlim : Order.IsSuccLimit ξ := by
    apply (isLUB_ciSup (f := b) Cardinal.bddAbove_of_small).isSuccLimit_of_notMem
      (range_nonempty _)
    rintro ⟨t,ht⟩
    exact (hlt t).ne ht
  obtain ⟨t⟩ := point_nonempty hθ
  have hχ := (hl t).trans (hlt t)
  have hle : ξ ≤ τ := ciSup_le fun x => (hu x).le
  obtain ⟨l,hlm,heq⟩ := intermediate_omegaStep hχ hlim m (hle.trans hm)
  have hc := (cof_ord_of_cardinal_sequence hb hlt he).trans
    ((Ordinal.cof_toType _).trans hθ.cof_ord)
  rw [Function.iterate_succ_apply'] at heq
  have hα := hk.trans (le_iterate_omegaStep χ l)
  have hs : ξ.IsSingular := heq.symm ▸ omegaStep_singular hα
  have hco : θ = ℵ₀ := hc.symm.trans (by rw [heq]; exact omegaStep_cof_eq hα)
  refine ⟨l,hlm,ξ,by rw [Function.iterate_succ_apply']; exact heq,hs,hχ,
    lt_of_le_of_ne hle (fun e => hs.not_isRegular (e.symm ▸ ht)),hc,hco,hr,hlt,?_⟩
  intro ρ hρ
  obtain ⟨x,hx⟩ := he ρ hρ
  exact ⟨x,fun y hy => hx.trans_le (hb.monotone hy)⟩

theorem Factors.edge_representation {b : Point θ → Cardinal.{u}}
    (hb : Factors b ξ) (hs : ξ.IsSingular) (hc : ξ.ord.cof = θ)
    (hθ : θ.IsRegular) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ)) :
    GammaRepresentable ξ (Order.succ ξ.ord.cof) ℵ₀ τ := by
  letI := point_nonempty hθ
  letI := Cardinal.noMaxOrder hθ.aleph0_le
  have hj : (SetIdeal.ofFilter (Filter.atTop : Filter (Point θ))).IsProper := by
    rw [← SetIdeal.dual_neBot_iff,SetIdeal.dual_ofFilter]
    infer_instance
  exact GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
    (Order.lt_succ_iff.mpr ((mk_ord_toType _).trans hc.symm).le)
    hb.regular hb.below hj (complete_aleph0 _)
    (fun ρ hρ => tail_eventually_iff.mpr (hb.tend ρ hρ)) ht h

end InfinitaryCombinatorics.PCF
