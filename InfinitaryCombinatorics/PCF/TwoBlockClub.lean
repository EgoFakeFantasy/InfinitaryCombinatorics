import InfinitaryCombinatorics.PCF.PacketClub
import InfinitaryCombinatorics.PCF.UpperCutTransfer
import InfinitaryCombinatorics.PCF.OmegaLimitClub

/-!
# An ω+1 club from packets and the second ω-limit obstruction

Compare Gitik–Schindler–Shelah, Sh:805, Theorem 2.7. This argument
uses finite packets, not a prescribed value of each prefix tcf.
There is still an extra hypothesis in the positive result below.
The necessary obstruction to failure has no such extra hypothesis.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Finite packets on a club suffice, with no additional numerical
bound on the pseudopower at the lower cuts. -/
theorem FiniteRowClub.omega_of_highPackets (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    {A : Cardinal.{u} → Set (Point δ × ℕ)} (hA : JechSystem (rowArray k) A)
    (hcut : ∀ i ∈ D, HighPackets k A D i) :
    OmegaOneClub k μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  obtain ⟨T,_,hT,hcl⟩ := highPackets_club hd hu hk hA hw hD hcut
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
    let p (j : Point δ) := (j,0)
    have hr := rowArray_regular (k := k) (fun j => (hu.trans (hk j)).le)
    have hp (j) : #(Point δ) < rowArray k (p j) :=
      (mk_ord_toType δ).trans_lt ((hk j).trans ((lt_omegaStep _).trans (Order.lt_succ _)))
    apply Order.lt_succ_iff.mp
    apply (below_iff_onSupport (a := rowArray k ∘ p) (fun j => hr (p j))).mp
      ((hA.generates _).comap p hr hp).small
    exact hon.mono (fun j hj => hcl i hti j (hE hj.1) hj.2)
  have htr := hlow.transfer_of_upper
    (fun i => isRegular_succ (((hu.trans (hk i)).trans (lt_omegaStep _)).le))
    (fun i => (mk_ord_toType δ).trans_lt ((hk i).trans
      ((lt_omegaStep _).trans (Order.lt_succ _)))) hB
    (fun _ => ((lt_omegaStep _).trans (Order.lt_succ _)).le)
    hg.monotone hc he hl ha hlt hupp
  exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hs),
    fun τ ht htcf => htr τ ht (htcf.mono subset_union_right)⟩

/-- The ceiling is the second ω-limit above each cut, rather
than the first successor of the first ω-limit. -/
theorem FiniteRowClub.omega_of_two_blocks (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hcut : ∀ i ∈ D, Order.IsSuccLimit i → pseudopower (k i) < omegaStep (omegaStep (k i))) :
    OmegaOneClub k μ := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hf' := hf
  choose C hC hrow using hf'
  have hlim := strictLimitPoints_isClub hcf (E := (univ : Set (Point δ)))
    (fun i => ⟨i,trivial,le_rfl⟩)
  have hall := IsClub.inter hcf hD (IsClub.inter hcf hlim (IsClub.iInter hcf hω hC))
  have ha (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨A,hA⟩ := jech_9_5 (rowArray_regular ha) (rowArray_progressive ha hp)
  refine hf.omega_of_highPackets hm hd hu hk hb hg hc he hw hall hA ?_
  intro i hi
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ hi.2.1
  have hs := hc.singular hg hl hu (hk i)
  have hμ : omegaStep (k i) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal (isClub_stationary hcf hlim) t
    have hsj := hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ hj) hu (hk j)
    exact (omegaStep_le (hg (hit.trans_le htj)) hsj).trans_lt (hb j)
  obtain ⟨N,hN⟩ := below_omegaStep (hcut i hi.1 hl)
  refine ⟨N,fun n hn => rowPacket_of_pp ha hp hg hc hA hl hs hm hμ
    (hN.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hn))) ?_⟩
  exact fun τ ht hu => hrow n τ ht (hu.mono (fun _ hj => mem_iInter.mp hj.2.2 n))

/-- Under the original row and ω-limit hypotheses, failure requires
stationarily many singular cuts reaching the second ω-limit. -/
theorem FiniteRowClub.stationary_two_blocks_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i | Order.IsSuccLimit i ∧ (k i).IsSingular ∧
      omegaStep (omegaStep (k i)) ≤ pseudopower (k i)} := by
  intro D hD
  by_contra h
  apply hn
  refine hf.omega_of_two_blocks hm hd hu hk hb hg hc he hw hD ?_
  intro i hi hl
  exact lt_of_not_ge (fun hlt =>
    h ⟨i,⟨hl,hc.singular hg hl hu (hk i),hlt⟩,hi⟩)

end InfinitaryCombinatorics.PCF
