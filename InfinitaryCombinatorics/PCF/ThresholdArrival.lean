import InfinitaryCombinatorics.PCF.ReceiverBound

/-!
# Sh:805, Theorem 2.7: the threshold returns at an actual block or a later original cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

/-- The traced subheights need not exhaust all the original heights.
Every cofinal subset retains the same true value, with its own
classification. Neither the target value nor its row addresses are
assumed to be below μ. -/
theorem RowThreshold.arrival (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    ∃ Z : Set ℕ, ReachableHeights c σ Z ∧
      (∀ Y ⊆ Z, IsCofinal Y → ReachableHeights c σ Y ∧ ReceiverArrival k μ t a c σ Y) ∧
      (σ ≤ μ → PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z) ∧
      (σ ≤ omegaSquareStep (k t) → PersistentLanding k t a c σ Z) := by
  have r := z.reachable p h
  exact ⟨_,r,fun _ hy hc => ⟨r.restrict p h hy hc,(r.restrict p h hy hc).arrival p h hd he⟩,
    r.rigidity p h hd he,r.square p h hd he⟩

theorem FiniteRowClub.stationary_arrival (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ Z, FirstGapLadder k μ S i t a e c ∧ RowThreshold k t c σ ∧
          ReachableHeights c σ Z ∧
          (∀ Y ⊆ Z, IsCofinal Y → ReachableHeights c σ Y ∧ ReceiverArrival k μ t a c σ Y) ∧
          (σ ≤ μ → PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z) ∧
          (σ ≤ omegaSquareStep (k t) → PersistentLanding k t a c σ Z) ∧
          ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
            ThresholdStage k i K σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_threshold hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,σ,_,p,_,_,_,z,_,_,hs,_⟩
  obtain ⟨Z,r,hr,hl,hw'⟩ := z.arrival p h hd he
  exact ⟨hi,hi',hik,hcf,t,e,c,σ,Z,p,z,r,hr,hl,hw',hs⟩

end InfinitaryCombinatorics.PCF
