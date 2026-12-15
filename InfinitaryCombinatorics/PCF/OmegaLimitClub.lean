import InfinitaryCombinatorics.PCF.OmegaRowSelection

/-!
# An ω+1 club under a local pp ceiling

Gitik–Schindler–Shelah, Sh:805, Theorem 2.7. The obstruction below is
obtained directly from the global finite-row hypotheses. The positive
club theorem includes an additional explicit upper bound on pp(kᵢ)
at club many cuts; it is not asserted here without that bound.

In particular, under the original row hypotheses a counterexample
to the desired global inclusion requires a stationary set of cuts
with pp(kᵢ) at least kᵢ^(+ω+2).
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- The conclusion only constrains the spectrum below μ; it is not a
claim that the whole product has no larger true cofinality. -/
def OmegaOneClub (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) : Prop :=
  ∃ C : Set (Point δ), IsClub C ∧
    ∀ τ < μ, OnSupport (fun j => Order.succ (omegaStep (k j))) C τ →
      τ ∈ range (fun j => Order.succ (omegaStep (k j)))

/-- A sufficiently low pp on a club, rather than a prescribed
cofinality of all prefix products at every finite level. -/
theorem FiniteRowClub.omega_of_pp_cuts (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → pseudopower (k i) ≤ Order.succ (omegaStep (k i))) :
    OmegaOneClub k μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨E,hE,hs,hsing,B,hB,hlow⟩ := hf.stationary_lower hd hu hk hg hc hw hD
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
  have hupp (i) (hi : i ∈ StrictLimitPoints E) :=
    hcut i (strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
      (strictLimitPoints_mono hE hi)) (hlim i hi)
  have htr := hlow.transfer
    (fun i => isRegular_succ (((hu.trans (hk i)).trans (lt_omegaStep _)).le))
    (fun i => (mk_ord_toType δ).trans_lt ((hk i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _)))) hB
    (fun _ => ((lt_omegaStep _).trans (Order.lt_succ _)).le)
    hg.monotone hc he hl ha hlt hupp
  exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hs),
    fun τ ht htcf => htr τ ht (htcf.mono subset_union_right)⟩

/-- Under just the original row and ω-step hypotheses, a failure
would require a stationary family of much larger pseudopowers
at the lower cuts. Singular cuts, not all indices, are tested. -/
theorem FiniteRowClub.stationary_large_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      Order.succ (Order.succ (omegaStep (k i))) ≤ pseudopower (k i)} := by
  intro D hD
  by_contra h
  apply hn
  refine hf.omega_of_pp_cuts hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  exact le_of_not_gt (fun hlt =>
    h ⟨i,⟨hl,hc.singular hg hl hu (hk i),Order.succ_le_iff.mpr hlt⟩,hi⟩)

end InfinitaryCombinatorics.PCF
