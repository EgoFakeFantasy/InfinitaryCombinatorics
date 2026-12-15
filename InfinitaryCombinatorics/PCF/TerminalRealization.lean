import InfinitaryCombinatorics.PCF.TerminalGap

/-!
# Ordinary pseudopower at the final stable cut

Sample exactly the cofinality of the base cardinal. The original
stable scale identifies the value sampled, while the product
calculation proves representability before taking the supremum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem StableTerminal.representable (h : StableTerminal k Y q τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hs : (k q).IsSingular) (hn : τ ∉ range (horizontalRow k 0)) :
    GammaRepresentable (k q) (Order.succ (k q).ord.cof) ℵ₀ τ := by
  have hgap := h.gap hu hk hg hs hn
  obtain ⟨hy,hx,hi,_,_,hv⟩ := h
  let a := horizontalRow k 0
  have hr (j) : (a j).IsRegular := rowArray_regular (fun j => (hu.trans (hk j)).le) (j,0)
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ Y) hx)
  obtain ⟨T,b,hT,hb,hp⟩ := singular_factors hs
  have hc' (t : T) : ∃ j ∈ Y, b t < k j := by
    obtain ⟨l,hlt,hlt'⟩ := hc q hl _ (hb.below t)
    obtain ⟨j,hj,hjl,_⟩ := hx.2 l hlt
    exact ⟨j,hj,hlt'.trans (hg hjl)⟩
  choose p hmem hlt using hc'
  have hf : Factors (a ∘ p) (k q) := by
    refine ⟨fun t => hr _,fun t => ?_,fun ξ hξ => ?_⟩
    · exact finStep_lt (hgap _ (hy (hmem t))) hs 1
    obtain ⟨t,ht⟩ := hb.tend _ hξ
    exact ⟨t,fun s hts => (ht s hts).trans
      ((hlt s).trans (base_lt_horizontalRow k 0 _))⟩
  obtain ⟨ν,V,ht,hu',he,hv'⟩ := hf.tail_tcf (hT.trans_lt hs.cof_ord_lt)
  have hpush := tcf_pushforward_of_small_fibres (b := a) p (fun _ => rfl) hr
    (fun j => by
      by_cases h : ∃ t, p t = j
      · obtain ⟨t,rfl⟩ := h
        exact (mk_set_le _).trans_lt ((hp t).trans
          ((hlt t).trans (base_lt_horizontalRow k 0 _)))
      have hm : #{t // p t = j} ≤ #(Point δ) :=
        mk_le_of_injective (f := fun _ => j) (fun x _ _ => (h ⟨x.val,x.property⟩).elim)
      exact (hm.trans_lt ((mk_ord_toType δ).trans_lt (hk j))).trans
        (base_lt_horizontalRow k 0 _)) hu'.isProper ht hv'
  have hle : (cutWindow Y q hi).Le (V.pushforward p) := by
    rintro Z ⟨j,hj,hz⟩
    obtain ⟨t,ht'⟩ := hb.tend _ (hg hj)
    exact V.subset_small (he t) fun s hs' hts =>
      hz (p s) (hmem s) (hg.lt_iff_lt.mp ((ht' _ hts).trans (hlt s))) hs'
  have hτ := unique_tcf a hpush (hv _ (hu'.pushforward p) hle)
  rw [← hτ]
  refine GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
    (Order.lt_succ_iff.mpr hT.le) hf.regular hf.below hu'.isProper (complete_aleph0 _) ?_ ht hv'
  intro ξ hξ
  obtain ⟨t,ht'⟩ := hf.tend _ hξ
  exact V.eventually_mono (he t) ht'


end InfinitaryCombinatorics.PCF
