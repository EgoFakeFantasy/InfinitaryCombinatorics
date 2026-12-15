import InfinitaryCombinatorics.PCF.TraceReflection

/-!
# Transfer from a stationary source to its closed set of limit points

It suffices to test for finite-row escapes along one stationary
source on a club of target cuts. The source itself need not be a
club, and it can be a prescribed stationary trace after thinning.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

theorem TracePlateau.transfer (h : TracePlateau k μ B C d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hT : IsClub T)
    (hcut : ∀ i ∈ T, HighPackets k B C i) :
    OmegaOneClub k μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨D,hD,hcl⟩ := stationary_packet_reflection (C := C) hd hu hk hB hw
    (stationary_mono (S := C ∩ T) (fun i hi => ⟨hi.1,hcut i hi.2⟩)
      (stationary_inter_isClub hcf h.stationary hT))
  let E := C ∩ (D ∩ T)
  have hE : E ⊆ D ∩ T := inter_subset_right
  have hs : PcfProject.Stationary E :=
    stationary_inter_isClub hcf h.stationary (hD.inter hcf hT)
  have h' := h.restrict hs inter_subset_left
  have hsing := h'.singular
  have h0 (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  have hlim (i) (hi : i ∈ StrictLimitPoints E) :=
    isSuccLimit_of_mem_strictLimitPoints_univ (strictLimitPoints_mono (subset_univ E) hi)
  have hl (i) (hi : i ∈ StrictLimitPoints E) := hc.singular hg (hlim i hi) hu (hk i)
  have ha (i) (_ : i ∈ StrictLimitPoints E) : Order.succ (omegaStep (k i)) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal hs t
    have hij := hit.trans_le htj
    exact hm.isSuccLimit.succ_lt ((omegaStep_le (hg hij) (hsing j hj)).trans_lt (hb _))
  have hlt (i) (hi : i ∈ StrictLimitPoints E) (j) (_ : j ∈ E) (hj : j < i) :
      Order.succ (omegaStep (k j)) < k i := by
    obtain ⟨z,hz,hjz,hzi⟩ := hi.2 j hj
    exact (hl i hi).isSuccLimit.succ_lt
      ((omegaStep_le (hg hjz) (hsing z hz)).trans_lt (hg hzi))
  have hupp (i) (hi : i ∈ StrictLimitPoints E) (ν)
      (hon : OnSupport (fun j => Order.succ (omegaStep (k j))) (E ∩ Iio i) ν) :
      ν ≤ Order.succ (omegaStep (k i)) := by
    have hti := strictLimitPoints_subset_of_dirSupClosed (hD.inter hcf hT).dirSupClosed
      (strictLimitPoints_mono hE hi)
    let p (j : Point δ) := (j,0)
    have hr := rowArray_regular (k := k) (fun j => (hu.trans (hk j)).le)
    have hp (j) : #(Point δ) < rowArray k (p j) :=
      (mk_ord_toType δ).trans_lt ((hk j).trans ((lt_omegaStep _).trans (Order.lt_succ _)))
    apply Order.lt_succ_iff.mp
    apply (below_iff_onSupport (a := rowArray k ∘ p) (fun j => hr (p j))).mp
      ((hB.generates _).comap p hr hp).small
    exact hon.mono (fun j hj => hcl i hti.1 (hcut i hti.2) j ⟨hj.1.1,hj.1.2.1⟩ hj.2)
  have hlow := omega_row_lower h0 hp hg hc hB h'.tail h'.rows hsing hl
  have htr := hlow.transfer_of_upper
    (fun i => isRegular_succ (((hu.trans (hk i)).trans (lt_omegaStep _)).le))
    (fun i => (mk_ord_toType δ).trans_lt ((hk i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _)))) (fun ν => (hB.generates ν).comap
      (fun j => (j,0)) (rowArray_regular h0)
      (fun j => (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))))
    (fun _ => ((lt_omegaStep _).trans (Order.lt_succ _)).le)
    hg.monotone hc he hl ha hlt hupp
  exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hs),
    fun τ ht htcf => htr τ ht (htcf.mono subset_union_right)⟩

end InfinitaryCombinatorics.PCF
