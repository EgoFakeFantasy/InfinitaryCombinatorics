import InfinitaryCombinatorics.PCF.MovingReadout

/-!
# A moving-row read at the top strictly dominates every real coordinate
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}

theorem CutRowData.scheduled_above (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hv : V.IsUltrafilterDual) (hs : ((pointNS hd h.uncountable).localize E).Le V)
    (ht : HasTrueCofinality (frame (scheduledEntry k r) V) (length τ)) : μ < τ := by
  let hb := h.scheduled r
  have hr := true_length_regular hb.regular hv.1 ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) fun hh => h.singular.not_isRegular (hh.symm ▸ hr)
  intro hlt
  obtain ⟨j,hj⟩ := he _ hlt
  have hh : V.Eventually (Ici j : Set _) := by
    exact hs _ ⟨_,isClub_Ici j,fun _ hx hn => hn.1 hx⟩
  have ho : OnSupport (scheduledEntry k r) (Ici j) τ :=
    ⟨V,hv,fun hn => (hv.small_iff_not_eventually _).mp hn hh,ht⟩
  obtain ⟨l,hl,hle⟩ := ho.lower hb.regular
  exact hle.not_gt ((hj.trans_le (h.strict.monotone hl)).trans
    (base_lt_horizontalRow k (r l) l))

theorem CutRowData.pair_small (h : CutRowData k μ G C) :
    #(Point δ × ℕ) ≤ δ := by
  simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,Point,mk_ord_toType]
  exact (mul_le_mul' le_rfl h.uncountable.le).trans_eq (mul_eq_self h.uncountable.le)

end InfinitaryCombinatorics.PCF
