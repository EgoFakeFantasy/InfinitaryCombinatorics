import InfinitaryCombinatorics.MAD.ChainUltrafilter
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Simultaneous images in the Stone–Čech remainder

If every infinite set can be thinned into an open piece of U, one free
ultrafilter sends a whole sequence of escaping maps into U. Countable
compactness then gives a common cluster point in U.
-/

namespace InfinitaryCombinatorics.FreeUltra
open Set SetIdeal Filter Topology

variable {U : Set FreeUltra}

/-- At a cluster point each clopen neighborhood contains terms with
infinitely many indices. The terms need not be distinct. -/
theorem sequence_cluster (hc : IsCountablyCompact U) (v : ℕ → FreeUltra)
    (hv : ∀ i, v i ∈ U) :
    ∃ q ∈ U, ∀ V ∈ q.val, {i | V ∈ (v i).val}.Infinite := by
  obtain ⟨q,hq,cluster⟩ := hc.seq_clusterPt v (Eventually.of_forall hv)
  refine ⟨q,hq,fun V hV => frequently_cofinite_iff_infinite.mp ?_⟩
  rw [Nat.cofinite_eq_atTop]
  exact mapClusterPt_iff_frequently.mp cluster (shadow V) ((clopen V).2.mem_nhds hV)

/-- All columns are mapped from the same free ultrafilter. -/
theorem simultaneous_maps
    (dense : ∀ s : Set ℕ, s.Infinite → ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ U)
    (f : ℕ → ℕ → ℕ) (esc : ∀ i, Tendsto (f i) atTop atTop) :
    ∃ (r : FreeUltra) (v : ℕ → FreeUltra), (∀ i, v i ∈ U) ∧
      ∀ i (V : Set ℕ), V ∈ (v i).val ↔ f i ⁻¹' V ∈ r.val := by
  let W := {s : Set ℕ // s.Infinite}
  have step (i : ℕ) (s : W) :
      ∃ t : W, t.val ⊆ s.val ∧ shadow (f i '' t.val) ⊆ U := by
    have many : (f i '' s.val).Infinite := by
      intro fin
      obtain ⟨b,hb⟩ := fin.bddAbove
      obtain ⟨N,tail⟩ := tendsto_atTop_atTop.mp (esc i) (b+1)
      obtain ⟨n,hn,late⟩ := s.property.exists_gt N
      exact Nat.not_succ_le_self b ((tail n late.le).trans (hb (mem_image_of_mem _ hn)))
    obtain ⟨A,sub,inf,inside⟩ := dense _ many
    let t := s.val ∩ f i ⁻¹' A
    have large : t.Infinite := by
      intro fin
      apply inf
      apply (fin.image (f i)).subset
      intro a ha
      obtain ⟨n,hn,rfl⟩ := sub ha
      exact ⟨n,⟨hn,ha⟩,rfl⟩
    have inc : f i '' t ⊆ A := image_subset_iff.mpr inter_subset_right
    exact ⟨⟨t,large⟩,inter_subset_left,
      (shadow_subset.mpr (almostSubset_of_subset inc)).trans inside⟩
  choose next sub hit using step
  let run : ℕ → W := Nat.rec (motive := fun _ => W) ⟨univ,infinite_univ⟩ next
  have dec : Antitone (fun n => (run n).val) :=
    antitone_nat_of_succ_le fun n => sub n (run n)
  obtain ⟨r,hr⟩ := chainLocus_nonempty dec (fun n => (run n).property)
  let v (i : ℕ) : FreeUltra := ⟨Ultrafilter.map (f i) r.val,(esc i).mono_left r.property⟩
  refine ⟨r,v,?_,fun _ _ => Iff.rfl⟩
  intro i
  apply hit i (run i)
  change f i ⁻¹' (f i '' (run (i+1)).val) ∈ (r.val : Filter ℕ)
  exact mem_of_superset (hr (i+1)) (subset_preimage_image _ _)

end InfinitaryCombinatorics.FreeUltra
