import InfinitaryCombinatorics.PCF.PacketLift
import InfinitaryCombinatorics.PCF.OmegaLimitClub
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# Countable-width packets at a limit of the original base sequence

A necessary condition on a counterexample to the global ω+1 club
in Sh:805, Theorem 2.7. No prescribed tcf at a finite row is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ μ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

/-- A packet at a missing ω+1 label cannot stop inside any ω block.
Even after deleting levels in an arbitrary way, provided cofinally
many remain, its base cardinals below the cut are cofinal. -/
theorem PersistentPacket.base_hits (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {S : Set ℕ} (hS : S ⊆ R) (hs : IsCofinal S) :
    ∀ ξ < χ, ∃ n ∈ S, ∃ i ∈ F n, ξ < k i ∧ omegaStep (k i) < χ := by
  have ht := h.representable hf hk hp
  have hm := ht.1
  have hne (i) : χ ≠ omegaStep (k i) := by
    intro heq
    have hb := ht.le_pp.trans_eq (ppGammaStrict_cof hm)
    rw [heq,hw i] at hb
    exact hbad ⟨i,le_antisymm (Order.succ_le_iff.mpr (heq.symm.trans_lt ht.2.1)) hb⟩
  have hit (ξ) (hξ : ξ < χ) :
      ∃ n ∈ S, ∃ i ∈ F n, ξ < finStep (k i) (n+1) ∧ omegaStep (k i) < χ := by
    obtain ⟨p,⟨hp',ha,hb⟩,_⟩ := (h.2.2 S hS hs ξ hξ).lower (rowArray_regular hk)
    obtain ⟨n,hn,i,hi,rfl⟩ := mem_iUnion₂.mp hp'
    exact ⟨n,hn,i,hi,ha,lt_of_le_of_ne
      (omegaStep_le ((lt_finStep_succ (k i) n).trans hb) hm) (hne i).symm⟩
  intro ξ hξ
  obtain ⟨n,_,i,_,hi,hi'⟩ := hit ξ hξ
  obtain ⟨m,hm',j,hj,hj',hj''⟩ := hit _ hi'
  refine ⟨m,hm',j,hj,?_,hj''⟩
  exact (hi.trans (finStep_lt_omegaStep _ _)).trans_le (le_of_not_gt fun hn =>
    (finStep_lt hn (omegaStep_singular (hk i)) (m+1)).not_ge hj'.le)

/-- The point is an actual limit of the original sequence, not a
postulated regular cardinal or an arbitrarily chosen small support.
Along the one selected set of levels the conclusion holds eventually
for each fixed lower bound. -/
theorem PersistentPacket.location [LinearOrder I] [WellFoundedLT I]
    (h : PersistentPacket k F R χ τ) (hf : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (ht : τ < μ) (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i)))) :
    ∃ t, Order.IsSuccLimit t ∧ k t = χ ∧
      ∀ ξ < χ, ∃ m : ℕ, ∀ n ∈ R, m ≤ n → ∃ j ∈ F n, ξ < k j ∧ j < t := by
  have hχ := (h.representable hf hk hp).2.1
  obtain ⟨x,hx⟩ := he _ (hχ.trans ht)
  obtain ⟨t,ht',hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨x,hx.le⟩
  change χ ≤ k t at ht'
  have hl (j) (hj : j < t) : k j < χ := lt_of_not_ge (fun he => hmin j he hj)
  have he' (ξ) (hξ : ξ < χ) : ∃ j < t, ξ < k j := by
    obtain ⟨n,_,j,_,hj,hb⟩ := h.base_hits hf hk hp hw hbad Subset.rfl h.1 ξ hξ
    exact ⟨j,hg.lt_iff_lt.mp (((lt_omegaStep _).trans hb).trans_le ht'),hj⟩
  have htlim : Order.IsSuccLimit t := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    obtain ⟨j,hj,_⟩ := he' 0 h.2.1
    refine ⟨⟨j,hj⟩,fun z hz => ?_⟩
    obtain ⟨i,hi,hzi⟩ := he' _ (hl z hz)
    exact ⟨i,trivial,hg.lt_iff_lt.mp hzi,hi⟩
  have hkt : k t = χ := by
    apply le_antisymm _ ht'
    by_contra! hn
    obtain ⟨j,hj,hj'⟩ := hc _ htlim χ hn
    exact (hl j hj).not_ge hj'.le
  refine ⟨t,htlim,hkt,fun ξ hξ => ?_⟩
  let S := {n ∈ R | ¬∃ j ∈ F n, ξ < k j ∧ j < t}
  by_contra hn
  have hco : IsCofinal S := by
    intro m
    by_contra hno
    exact hn ⟨m,fun n hn' hmn => Classical.byContradiction fun hb => hno ⟨n,⟨hn',hb⟩,hmn⟩⟩
  obtain ⟨n,hn,j,hj,hξj,hb⟩ := h.base_hits hf hk hp hw hbad inter_subset_left hco ξ hξ
  exact hn.2 ⟨j,hj,hξj,hg.lt_iff_lt.mp (((lt_omegaStep _).trans hb).trans_le ht')⟩

variable {δ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- From a global failure on the ω+1 row, obtain an actual missing
label on a subclub of any prescribed club and a countable collection
of finite rows representing it robustly at a fixed countable cut. -/
theorem FiniteRowClub.countable_packet_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {D : Set (Point δ)} (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ F R t, FiniteRowPacket b E τ F ∧ PersistentPacket b F R (b t) τ ∧
        Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
        b t < τ ∧ τ ≤ pseudopower (b t) ∧
        ∀ ξ < b t, ∃ m : ℕ, ∀ n ∈ R, m ≤ n → ∃ j ∈ F n, ξ < b j ∧ j < t := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose C hC hrow using hf
  let E := D ∩ ⋂ n, C n
  have hE : IsClub E := hD.inter hcf (IsClub.iInter hcf hω hC)
  have hn : ¬ ∀ τ < μ, OnSupport (fun j => Order.succ (omegaStep (b j))) E τ →
      τ ∈ range (fun j => Order.succ (omegaStep (b j))) := fun h => hbad ⟨E,hE,h⟩
  push Not at hn
  obtain ⟨τ,ht,hs,hb⟩ := hn
  have h0 (i) := (hu.trans (hk i)).le
  have hp' (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨F,hF⟩ := finiteRowPacket_of_support h0 hp' hw
    (fun n ν hν ho => hrow n ν hν (ho.mono fun _ hi => mem_iInter.mp hi.2 n)) ht hs
  obtain ⟨R,χ,hR⟩ := hF.persistent h0
  obtain ⟨t,ht',rfl,hfinal⟩ := hR.location hF h0 hp' hg hc he hw ht hb
  have hrep := hR.representable hF h0 hp'
  exact ⟨E,inter_subset_left,hE,τ,ht,hs,hb,F,R,t,hF,hR,ht',
    (hc.cof_eq_at hg ht').symm.trans (hR.cof hF.1 h0 hp').2,hrep.1,hrep.2.1,
    hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1),hfinal⟩

end InfinitaryCombinatorics.PCF
