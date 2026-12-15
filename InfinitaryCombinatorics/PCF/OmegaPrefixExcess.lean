import InfinitaryCombinatorics.PCF.TwoBlockClub

/-!
# A stationary obstruction on every club

Failure of the ω+1 conclusion in Sh:805, Theorem 2.7 would force
strict excess on actual prefix spectra, even after first restricting
the entire sequence to an arbitrary club. These possible cofinalities
are not claimed to arise modulo the bounded ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- The ω+1 row on the strict prefix has a label strictly larger
than the ω+1 label at the cut. -/
def OmegaPrefixExcess (k : Point δ → Cardinal.{u}) (D : Set (Point δ)) (i : Point δ) : Prop :=
  ∃ ν, Order.succ (omegaStep (k i)) < ν ∧
    OnSupport (fun j => Order.succ (omegaStep (k j))) (D ∩ Iio i) ν

/-- The club D is fixed *before* finding a stationary set of cuts.
The witness at each cut must come from the D-restricted prefix. -/
theorem FiniteRowClub.stationary_excess (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i ∈ D | Order.IsSuccLimit i ∧ OmegaPrefixExcess k D i} := by
  intro F hF
  by_contra h
  apply hn
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hT := hD.inter hcf hF
  obtain ⟨E,hE,hs,hsing,B,hB,hlow⟩ := hf.stationary_lower hd hu hk hg hc hw hT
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
    have hti := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed
      (strictLimitPoints_mono hE hi)
    exact le_of_not_gt (fun hgt => h ⟨i,⟨hti.1,hlim _ hi,ν,hgt,
      hon.mono (fun _ hj => ⟨(hE hj.1).1,hj.2⟩)⟩,hti.2⟩)
  have htr := hlow.transfer_of_upper
    (fun i => isRegular_succ (((hu.trans (hk i)).trans (lt_omegaStep _)).le))
    (fun i => (mk_ord_toType δ).trans_lt ((hk i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _)))) hB
    (fun _ => ((lt_omegaStep _).trans (Order.lt_succ _)).le)
    hg.monotone hc he hl ha hlt hupp
  exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hs),
    fun τ ht htcf => htr τ ht (htcf.mono subset_union_right)⟩

end InfinitaryCombinatorics.PCF
