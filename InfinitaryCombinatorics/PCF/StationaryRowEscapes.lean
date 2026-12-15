import InfinitaryCombinatorics.PCF.PacketWindows
import InfinitaryCombinatorics.PCF.PacketCriterion

/-!
# Simultaneous escapes along a stationary set

Motivated by the ω+1 transfer in Sh:805, Theorem 2.7. The same
club works for all the positive finite rows. Failure produces genuine
terminal ultrafilters witnessing large jumps in prescribed windows
at the same stationary set of singular cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {μ δ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}

/-- Every club contains a common trace C and a stationary set of cuts
exhibiting all three obstructions at once: large pp, prefix excess,
and terminal escapes in every sufficiently late window. The function
R and the starting index N are the same for all the selected cuts. -/
theorem FiniteRowClub.stationary_windows_of_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    {D : Set (Point δ)} (hD : IsClub D)
    (hn : ¬ OmegaOneClub k μ) :
    ∃ C ⊆ D, IsClub C ∧
      (∀ n : ℕ, ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
        τ ∈ range (fun j => finStep (k j) (n+1))) ∧
      ∃ R : ℕ → ℕ, (∀ n, n ≤ R n) ∧ ∃ N : ℕ, ∃ S ⊆ C, PcfProject.Stationary S ∧
        ∀ i ∈ S, Order.IsSuccLimit i ∧ (k i).IsSingular ∧
          omegaStep (omegaStep (k i)) ≤ pseudopower (k i) ∧ OmegaPrefixExcess k C i ∧
          ∀ n ≥ N, ∃ m ∈ Icc n (R n), RowEscape k C i m := by
  classical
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
  let P := D ∩ (StrictLimitPoints univ ∩ ⋂ n, C n)
  have hactual (n : ℕ) (τ) (ht : τ < μ)
      (hon : OnSupport (fun j => finStep (k j) (n+1)) P τ) :=
    hrow n τ ht (hon.mono (fun _ hj => mem_iInter.mp hj.2.2 n))
  obtain ⟨T,ht,hT,R,hR,hfail⟩ := packet_windows hd hu hk hA hw hall
  have hstat := hf.stationary_excess hm hd hu hk hb hg hc he hw hT hn
  choose! N hN using fun i (hi : i ∈ {i ∈ T | Order.IsSuccLimit i ∧ OmegaPrefixExcess k T i}) =>
    hfail i hi.1 hi.2.2
  obtain ⟨s,S,hS,hstat',hconst⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω N hstat
  refine ⟨P,inter_subset_left,hall,hactual,R,hR,s,S,fun _ hi => ht (hS hi).1,hstat',?_⟩
  intro i hi
  have h := hS hi
  have hl := h.2.1
  have hs := hc.singular hg hl hu (hk i)
  have hμ : omegaStep (k i) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal (isClub_stationary hcf hlim) t
    have hsj := hc.singular hg (isSuccLimit_of_mem_strictLimitPoints_univ hj) hu (hk j)
    exact (omegaStep_le (hg (hit.trans_le htj)) hsj).trans_lt (hb j)
  have hbad (n) (hns : s ≤ n) := hN i h n ((show N i = s from hconst hi).trans_le hns)
  refine ⟨hl,hs,?_,?_,?_⟩
  · apply le_of_not_gt
    intro hpp
    obtain ⟨w,hw'⟩ := below_omegaStep hpp
    obtain ⟨m,hm',hnot⟩ := hbad (max s w) (le_max_left _ _)
    have hwm := (le_max_right s w).trans hm'.1
    exact hnot (rowPacket_of_pp ha hp hg hc hA hl hs hm hμ
      (hw'.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hwm))) (hactual m))
  · obtain ⟨ν,hν,hon⟩ := h.2.2
    exact ⟨ν,hν,hon.mono (fun _ hj => ⟨ht hj.1,hj.2⟩)⟩
  intro n hsn
  obtain ⟨m,hm',hnot⟩ := hbad n hsn
  exact ⟨m,hm',not_not.mp (fun hx =>
    hnot ((rowPacket_iff_no_escape ha hp hg hc hA hl hs hm hμ (hactual m)).mpr hx))⟩

end InfinitaryCombinatorics.PCF
