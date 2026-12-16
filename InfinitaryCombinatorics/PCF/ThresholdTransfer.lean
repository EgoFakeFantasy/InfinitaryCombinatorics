import InfinitaryCombinatorics.PCF.ThresholdResponse

/-!
# Sh:805, Theorem 2.7: unanchored common threshold on the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

/-- The minimum horizontal reading is fixed before the test ideal.
No single receiver address or eventual stability of its block is needed. -/
theorem FiniteRowClub.stationary_threshold (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          (∀ m, (k (e m)).IsSingular) ∧ (GapAnchor k t a c ∨ GapCutOmission k i t a e c) ∧
          k i < σ ∧ RowThreshold k t c σ ∧
          (SlopeBlock k t a c → σ = horizontalRow k 0 t) ∧
          (∃ Z : Set ℕ, IsCofinal Z ∧ HasTrueCofinality
            (frame (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z)) (length σ)) ∧
          (∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ThresholdStage k i K σ (c 0)) ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
            ThresholdResponse k i U σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,_,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_scale_rigidity hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p,_,hsing,hr⟩
  obtain ⟨σ,z⟩ := p.threshold h hs
  have hiσ := ((hg p.later).trans (base_lt_horizontalRow k 0 t)).trans_le z.receiver
  exact ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,σ,hl,
    ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩,
    hsing,hr,hiσ,z,z.eq_of_block p h,z.frechet p h,fun _ hj hj' => z.stage p h hs hj hj',
    fun _ hv hj => (z.stage p h hs hv.1 hj).response hv hiσ⟩

end InfinitaryCombinatorics.PCF
