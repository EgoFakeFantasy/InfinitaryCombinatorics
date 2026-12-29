import InfinitaryCombinatorics.MAD.TracePullback

/-!
# Positive selection along a map

Failure for one prescribed old family is simultaneous Katětov reduction
by the same map. When the old family varies, the existence of a
counterexample is determined by the traces alone.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal

variable {ι : Type} {K : ι → SetIdeal ℕ} {J : SetIdeal ℕ}
  {T : Set ℕ} {p : ℕ → ℕ} {θ : Cardinal.{0}}

theorem no_selection_iff_katetovMaps :
    (¬ ∃ Z ⊆ T, Positive J Z ∧ p '' Z ∈ componentSets K) ↔
      ∀ i, KatetovMap (K i) (J.localize (· ∈ T)) p := by
  constructor
  · intro no i s hs
    change J.Small (· ∈ ((p ⁻¹' s) ∩ T : Set ℕ))
    by_contra pos
    exact no ⟨_,inter_subset_right,pos,i,(K i).subset_small hs
      fun _ m => image_preimage_subset p s (image_mono inter_subset_left m)⟩
  · rintro maps ⟨Z,sub,pos,i,small⟩
    exact pos (J.subset_small (maps i _ small) fun _ m => ⟨mem_image_of_mem p m,sub m⟩)

/-- A trace obstruction persists on any smaller domain which remains
positive modulo all the components. -/
theorem TraceObstruction.mono (obs : TraceObstruction K J T θ)
    {W : Set ℕ} (sub : W ⊆ T) (pos : Positive (generatedMod J (componentSets K)) W) :
    TraceObstruction K J W θ := by
  have inc : activeTraces K J W ⊆ activeTraces K J T := by
    rintro i ⟨E,he,large⟩
    exact ⟨E,he,fun small => large (J.subset_small small fun _ m => ⟨m.1,sub m.2⟩)⟩
  refine ⟨pos,(mk_le_mk_of_subset inc).trans obs.2.1,fun i hi => ?_⟩
  obtain ⟨D,_,small,top⟩ := obs.2.2 i (inc hi)
  exact ⟨D ∩ W,inter_subset_right,(K i).subset_small small fun _ m => m.1,
    fun E he => J.subset_small (top E he) fun _ m =>
      ⟨⟨m.1.1,sub m.1.2⟩,fun h => m.2 ⟨h,m.1.2⟩⟩⟩

theorem componentSets_restrictAlong (K : ι → SetIdeal ℕ) (p : ℕ → ℕ) (a : Set ℕ) :
    a ∈ componentSets (fun i => (K i).restrictAlong p) ↔ p '' a ∈ componentSets K :=
  exists_congr fun i => small_restrictAlong_iff (K i) p a

/-- The target test retains multiplicities through the localized
pushforward. It applies at every cardinal bound. -/
theorem positiveSelection_restrictAlong_iff (hj : Admissible J)
    (orth : OrthogonalIdeals K) (hk : ∀ i, PIdeal (K i)) (hp : FiniteToOne p) :
    PositiveSelection (fun i => (K i).restrictAlong p) J T θ ↔
      ¬ TraceObstruction K ((J.localize (· ∈ T)).pushforward p) (p '' T) θ := by
  rw [positiveSelection_iff hj (orth.restrictAlong hp) (fun i => (hk i).restrictAlong hp),
    traceObstruction_restrictAlong_iff]

/-- For decreasing chains the only maximum-trace test is uniform eventual
width loss. Even overlapping locally finite blocks are allowed here. -/
theorem positiveSelection_chains_iff {A : ι → ℕ → Set ℕ} {C : ℕ → Set ℕ}
    (dec : ∀ i, Antitone (A i))
    (orth : OrthogonalIdeals (fun i => chainPIdeal (A i))) (hp : FiniteToOne p)
    (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (proper : (blockWidth C).IsProper) :
    let L := fun i => (chainPIdeal (A i)).restrictAlong p
    PositiveSelection L (blockWidth C) T θ ↔
      (Positive (generatedMod (blockWidth C) (componentSets L)) T →
       #(activeTraces L (blockWidth C) T) ≤ θ →
       ∃ i ∈ activeTraces L (blockWidth C) T, ¬ WidthLoss (fun n => p ⁻¹' A i n) C T) := by
  intro L
  rw [positiveSelection_iff (blockWidth_admissible proper) (orth.restrictAlong hp)
    (fun i => (chainPIdeal_pIdeal (A i)).restrictAlong hp)]
  have test (i) : HasTraceMaximum (L i) (blockWidth C) T ↔
      WidthLoss (fun n => p ⁻¹' A i n) C T := by
    unfold L
    rw [chainPIdeal_restrictAlong _ hp]
    exact hasTraceMaximum_blockWidth_iff (fun _ _ le => preimage_mono (dec i le)) hc hl
  constructor
  · intro no pos le
    by_contra! h
    exact no ⟨pos,le,fun i hi => (test i).mpr (h i hi)⟩
  rintro h ⟨pos,le,top⟩
  obtain ⟨i,hi,fail⟩ := h pos le
  exact fail ((test i).mp (top i hi))

end InfinitaryCombinatorics.MADTheory
