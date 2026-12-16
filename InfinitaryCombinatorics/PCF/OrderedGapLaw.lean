import InfinitaryCombinatorics.PCF.StrictOwnerGaps

/-!
# Actual stationary anchor gaps yield split ultra fibres
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem FiniteRowClub.stationary_gap_relay (hf : FiniteRowClub k μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hS : PcfProject.Stationary S) :
    ∃ C ⊆ S, ∃ E d y q V, OrderedGap k μ G C E d y q V := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,hsub,d,ht⟩ := hf.trace_plateau hd hu hk hg hc hw hG hS
  obtain ⟨F,hF,ha⟩ := row_anchor_club hd hu hk hG ht.stationary ht.rows
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hs := stationary_inter_isClub (hco.trans_ne hu.ne') ht.stationary hF
  obtain ⟨y,q,hy,hq⟩ := strict_owner_gaps hd hs
  have hex (j) : ∃ L : Ideal (Point δ), L.IsUltrafilterDual ∧
      (j ∈ C ∩ F → CutLaw C (y j) L ∧ RowAnchor μ G j L) := by
    by_cases hj : j ∈ C ∩ F
    · obtain ⟨L,hL,hA⟩ := ha _ (hy j).1.2 j hj (hy j).2.1
      exact ⟨L,hL.ultra,fun _ => ⟨hL,hA⟩⟩
    exact ⟨_,Ideal.excludePoint_isUltrafilterDual j,fun h => (hj h).elim⟩
  choose V hv hz using hex
  exact ⟨C,hsub,C ∩ F,d,y,q,V,ht,inter_subset_left,hs,hy,hq,hv,hz⟩

theorem OrderedGap.inside (w : OrderedGap k μ G C E d y q V) (hj : j ∈ E) :
    (V j).Eventually fun l => l ∈ C ∧ j < l ∧ l < y j ∧ q l = j ∧ l ∉ E := by
  have h := (w.active j hj).1
  exact (V j).eventually_mono ((V j).eventually_and h.sites (h.finalSeg j (w.next j).2.1))
    fun l hl => ⟨hl.1.1,hl.2,hl.1.2,w.cells j hj l hl.2 hl.1.2⟩

theorem OrderedGap.split (w : OrderedGap k μ G C E d y q V)
    (hj : J.IsProper) (he : J.Eventually E) : SplitLaw J V E q :=
  ⟨hj,he,fun j _ => (w.ultra j).1,fun j h =>
    (V j).eventually_mono (w.inside h) fun _ hl => hl.2.2.2.1⟩

theorem OrderedGap.refine (w : OrderedGap k μ G C E d y q V)
    (hj : J.IsProper) (he : J.Eventually E) (hle : (J.fubini V).Le U) :
    J.Le (U.pushforward q) ∧ U = (U.pushforward q).fubini V :=
  (w.split hj he).ultra_refinement (fun j _ => w.ultra j) hle

end InfinitaryCombinatorics.PCF
