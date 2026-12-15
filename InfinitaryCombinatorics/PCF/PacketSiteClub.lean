import InfinitaryCombinatorics.PCF.PacketFusion
import InfinitaryCombinatorics.PCF.CountableRowClub

/-!
# A countable cut seen by the prescribed horizontal ultrafilter

We obtain a statement in the order of the *original base indices*.
The single packet map is fixed even before choosing that ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ} {t : I}

/-- The cut simultaneously bounds the original sites, is approached
by their finite replacements from below, and is revisited after every
common unbounded thinning. -/
theorem UniformPacketCut.sites (h : UniformPacketCut k p U R (k t))
    (hm : FinitePacketMap k C τ B F p)
    (hr : PersistentPacket k F R (k t) τ)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hg : StrictMono k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i)))) :
    U.Eventually (Iio t) ∧
      (∀ j < t, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ R → j < p i n) ∧
      ∀ S ⊆ R, IsCofinal S → U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
  have hf := hm.packet hk hp hw hB hu hc ht
  have hh (S : Set ℕ) (hS : S ⊆ R) (hs : IsCofinal S) :
      U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
    apply U.eventually_mono (h.1.2 S hS hs)
    intro i hi m
    obtain ⟨n,⟨hn,hl⟩,hln⟩ := hi m
    exact ⟨n,⟨hn,hg.lt_iff_lt.mp ((lt_finStep_succ (k (p i n)) n).trans hl)⟩,hln⟩
  refine ⟨?_,fun j hj => ?_,hh⟩
  · apply U.eventually_mono (U.eventually_and
      (hm.eventually hk hp hB hu hc ht) (hh R Subset.rfl hr.1))
    rintro i ⟨⟨m,hmi⟩,hhi⟩
    obtain ⟨n,⟨_,hn⟩,hl⟩ := hhi m
    have ho : OnSupport (rowArray k) (B (rowArray k (packetCoord p i n))) (finStep (k i) (n+1)) :=
      subset_pcfClosure (rowArray_regular hk) _ (hmi n hl).2.2
    have hi : finStep (k i) (n+1) ≤ finStep (k (p i n)) (n+1) :=
      Order.lt_succ_iff.mp ((below_iff_onSupport (rowArray_regular hk)).mp
        (hB.generates _).small _ ho)
    exact lt_of_le_of_lt (hg.le_iff_le.mp ((finStep_strictMono_base _).le_iff_le.mp hi)) hn
  obtain ⟨_,_,l,_,hjl,hlt⟩ :=
    hr.base_hits hf hk hp hw hbad Subset.rfl hr.1 _ (hg hj)
  apply U.eventually_mono (h.2 _ hlt)
  rintro i ⟨m,hmi⟩
  refine ⟨m,fun n hn hmem => hg.lt_iff_lt.mp ?_⟩
  by_contra! hle
  exact (finStep_lt ((hle.trans_lt hjl).trans (lt_omegaStep _)) (omegaStep_singular (hk l)) (n+1)).not_ge
    (hmi n hn hmem).le

variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- Conditional on failure of the global ω+1 conclusion, the choices
of club, missing label, generators and finite replacements precede
the quantifier over all witnessing horizontal ultrafilters. -/
theorem FiniteRowClub.prescribed_packet_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {D : Set (Point δ)} (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ B F p, JechSystem (rowArray b) B ∧ FinitePacketMap b E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (b j))) U) (length τ) →
          ∃ R t, PersistentPacket b F R (b t) τ ∧ UniformPacketCut b p U R (b t) ∧
            Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
            b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (Iio t) ∧
            (∀ j < t, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ R → j < p i n) ∧
            ∀ S ⊆ R, IsCofinal S → U.Eventually fun i => IsCofinal {n ∈ S | p i n < t} := by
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
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular h0) (rowArray_progressive h0 hp')
  obtain ⟨F,p,hm⟩ := finitePacketMap_exists h0 hp' hw hB ht (C := E)
    (fun n ν hν ho => hrow n ν hν (ho.mono fun _ hi => mem_iInter.mp hi.2 n))
  refine ⟨E,inter_subset_left,hE,τ,ht,hs,hb,B,F,p,hB,hm,fun U hu' hE' ht' => ?_⟩
  have hF := hm.packet h0 hp' hw hB hu' hE' ht'
  obtain ⟨R,χ,hR,hcut⟩ := hm.uniform h0 hp' hw hB hu' hE' ht'
  obtain ⟨t,htlim,rfl,_⟩ := hR.location hF h0 hp' hg hc he hw ht hb
  have hrep := hR.representable hF h0 hp'
  exact ⟨R,t,hR,hcut,htlim,(hc.cof_eq_at hg htlim).symm.trans (hR.cof hm.finite h0 hp').2,
    hrep.1,hrep.2.1,hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1),
    hcut.sites hm hR h0 hp' hg hw hB hu' hE' ht' hb⟩

end InfinitaryCombinatorics.PCF
