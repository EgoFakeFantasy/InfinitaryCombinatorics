import InfinitaryCombinatorics.MAD.ChainPIdeal
import InfinitaryCombinatorics.Filters.Blass

/-!
# Restricting ideals and transporting traces

Finite-to-one maps pull finite errors back to finite errors, preserving
P-ideals and the ideals of pseudointersections. For the two trace tests
we can use arbitrary maps by localizing to T before taking the pushforward.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

/-- The set form of the predicate criterion for restriction. -/
theorem small_restrictAlong_iff (K : SetIdeal ℕ) (p : ℕ → ℕ) (s : Set ℕ) :
    (K.restrictAlong p).Small (· ∈ s) ↔ K.Small (· ∈ p '' s) := by
  rw [K.restrictAlong_small_iff]
  exact iff_of_eq (congrArg K.Small (funext fun _ => propext (exists_congr fun _ => and_comm)))

private theorem small_preimage_restrictAlong {K : SetIdeal ℕ} (p : ℕ → ℕ)
    {s : Set ℕ} (hs : K.Small (· ∈ s)) :
    (K.restrictAlong p).Small (· ∈ (p ⁻¹' s : Set ℕ)) :=
  (small_restrictAlong_iff K p _).mpr
    (K.subset_small hs fun _ m => image_preimage_subset p s m)

private theorem almost_image_iff_preimage {p : ℕ → ℕ} (hp : FiniteToOne p)
    (s t : Set ℕ) : AlmostSubset (p '' s) t ↔ AlmostSubset s (p ⁻¹' t) := by
  constructor
  · intro h
    exact (hp _ h).subset fun _ m => ⟨mem_image_of_mem p m.1,m.2⟩
  · intro h
    unfold AlmostSubset
    rw [← image_sdiff_preimage]
    exact h.image p

theorem PIdeal.restrictAlong {K : SetIdeal ℕ} {p : ℕ → ℕ}
    (hk : PIdeal K) (hp : FiniteToOne p) : PIdeal (K.restrictAlong p) := by
  intro s hs
  obtain ⟨t,ht,sub⟩ := hk (fun i => p '' s i)
    (fun i => (small_restrictAlong_iff K p _).mp (hs i))
  exact ⟨p ⁻¹' t,small_preimage_restrictAlong p ht,fun i =>
    (almost_image_iff_preimage hp (s i) t).mp (sub i)⟩

theorem chainPIdeal_restrictAlong (A : ℕ → Set ℕ) {p : ℕ → ℕ} (hp : FiniteToOne p) :
    (chainPIdeal A).restrictAlong p = chainPIdeal (fun n => p ⁻¹' A n) := by
  apply PcfProject.Ideal.ext
  intro q
  let s := {i | q i}
  refine (small_restrictAlong_iff (chainPIdeal A) p s).trans ?_
  exact forall_congr' fun n => almost_image_iff_preimage hp s (A n)

theorem traceActive_restrictAlong_iff (K J : SetIdeal ℕ) (p : ℕ → ℕ) (T : Set ℕ) :
    TraceActive (K.restrictAlong p) J T ↔
      TraceActive K ((J.localize (· ∈ T)).pushforward p) (p '' T) := by
  constructor
  · rintro ⟨E,hE,pos⟩
    refine ⟨p '' E,(small_restrictAlong_iff K p E).mp hE,?_⟩
    intro small
    change J.Small (fun i => p i ∈ p '' E ∩ p '' T ∧ i ∈ T) at small
    exact pos (J.subset_small small fun _ m =>
      ⟨⟨mem_image_of_mem p m.1,mem_image_of_mem p m.2⟩,m.2⟩)
  · rintro ⟨E,hE,pos⟩
    refine ⟨p ⁻¹' E,small_preimage_restrictAlong p hE,?_⟩
    intro small
    apply pos
    change J.Small (fun i => p i ∈ E ∩ p '' T ∧ i ∈ T)
    exact J.subset_small small fun _ m => ⟨m.1.1,m.2⟩

/-- A maximum pushes forward by taking its image. In the reverse direction
use the entire preimage within T, including every point of each fiber. -/
theorem hasTraceMaximum_restrictAlong_iff (K J : SetIdeal ℕ) (p : ℕ → ℕ) (T : Set ℕ) :
    HasTraceMaximum (K.restrictAlong p) J T ↔
      HasTraceMaximum K ((J.localize (· ∈ T)).pushforward p) (p '' T) := by
  constructor
  · rintro ⟨D,sub,small,top⟩
    refine ⟨p '' D,image_mono sub,(small_restrictAlong_iff K p D).mp small,?_⟩
    intro E hE
    change J.Small (fun i => p i ∈ ((E ∩ p '' T) \ p '' D) ∧ i ∈ T)
    apply J.subset_small (top _ (small_preimage_restrictAlong p hE))
    exact fun _ m => ⟨⟨m.1.1.1,m.2⟩,fun d => m.1.2 (mem_image_of_mem p d)⟩
  · rintro ⟨D,_,small,top⟩
    refine ⟨(p ⁻¹' D) ∩ T,inter_subset_right,
      (K.restrictAlong p).subset_small (small_preimage_restrictAlong p small) (fun _ m => m.1),?_⟩
    intro E hE
    have bound := top (p '' E) ((small_restrictAlong_iff K p E).mp hE)
    change J.Small (fun i => p i ∈ ((p '' E ∩ p '' T) \ D) ∧ i ∈ T) at bound
    apply J.subset_small bound
    exact fun _ m => ⟨⟨⟨mem_image_of_mem p m.1.1,mem_image_of_mem p m.1.2⟩,
      fun d => m.2 ⟨d,m.1.2⟩⟩,m.1.2⟩

end InfinitaryCombinatorics.SetIdeal
