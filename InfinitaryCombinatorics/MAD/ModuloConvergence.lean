import InfinitaryCombinatorics.MAD.PositiveConvergence
import InfinitaryCombinatorics.MAD.ModuloPPlus
import InfinitaryCombinatorics.MAD.BlockPresentation
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Positive cluster points after adjoining almost disjoint sets

For a given sequence it suffices to have positive cluster points on the
positive subsets of the prescribed domain. Countable compactness combines
the cluster points of infinitely many positive traces. This argument does
not require any separation axiom or bound on the family of generators.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology

variable {X : Type*} [TopologicalSpace X] [CountablyCompactSpace X]
  {J : SetIdeal ℕ} {A : Set (Set ℕ)} {Y : Set ℕ}

theorem infinite_visits (u : ℕ → X) :
    ∃ x, ∀ V ∈ 𝓝 x, {n | u n ∈ V}.Infinite := by
  obtain ⟨x,_,hx⟩ := CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt u
    (Eventually.of_forall fun _ => mem_univ _)
  refine ⟨x,fun V hV => frequently_cofinite_iff_infinite.mp ?_⟩
  rw [Nat.cofinite_eq_atTop]
  exact mapClusterPt_iff_frequently.mp hx V hV

omit [CountablyCompactSpace X] in
/-- Keep the positive cluster points in a prescribed countably compact
part of the target. The sequence itself may lie outside that part. -/
theorem ADMod.generatedMod_cluster_in {W : Set X} (ha : ADMod J A)
    (compact : IsCountablyCompact W) (hy : Positive (generatedMod J A) Y)
    (u : ℕ → X) (base : ∀ B ⊆ Y, Positive J B → ∃ x ∈ W, ∀ V ∈ 𝓝 x, Positive J (B ∩ u ⁻¹' V)) :
    ∃ x ∈ W, ∀ V ∈ 𝓝 x, Positive (generatedMod J A) (Y ∩ u ⁻¹' V) := by
  let F := supportMod J A Y
  rcases F.finite_or_infinite with fin | inf
  · have sub : F ⊆ A := fun _ h => h.1
    have pos : Positive J (Y \ ⋃₀ F) :=
      fun h => hy ((generatedMod_small J A Y).mpr ⟨F,fin,sub,h⟩)
    obtain ⟨x,inside,hx⟩ := base _ sdiff_subset pos
    refine ⟨x,inside,fun V hV small => hx V hV ?_⟩
    have covered := (ha.supportMod_subset_iff (s := Y ∩ u ⁻¹' V) small fin sub).mp
      (fun _ h => ⟨h.1,fun h' => h.2 (J.subset_small h' fun _ m => ⟨m.1.1,m.2⟩)⟩)
    exact J.subset_small covered fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩
  · let e : ℕ ↪ F := inf.natEmbedding F
    choose y mem hits using fun i => base (Y ∩ (e i).val) inter_subset_left (e i).property.2
    obtain ⟨x,inside,hit⟩ := compact.seq_clusterPt y (Eventually.of_forall mem)
    have hx (V) (hV : V ∈ 𝓝 x) : {i | y i ∈ V}.Infinite := by
      apply frequently_cofinite_iff_infinite.mp
      rw [Nat.cofinite_eq_atTop]
      exact mapClusterPt_iff_frequently.mp hit V hV
    refine ⟨x,inside,?_⟩
    intro V hV small
    obtain ⟨U,sub,op,hU⟩ := mem_nhds_iff.mp hV
    have inj : Function.Injective (fun i => (e i).val) :=
      Subtype.val_injective.comp e.injective
    have fin := ha.supportMod_finite (s := Y ∩ u ⁻¹' V) small
    apply hx U (op.mem_nhds hU)
    apply (fin.preimage inj.injOn).subset
    intro i hi
    refine ⟨(e i).property.1,fun h => hits i U (op.mem_nhds hi) ?_⟩
    exact J.subset_small h fun _ m => ⟨⟨m.1.1,sub m.2⟩,m.1.2⟩

/-- Positive cluster points for the base ideal give a positive cluster
point for the generated ideal on the original set Y. -/
theorem ADMod.generatedMod_cluster (ha : ADMod J A) (hy : Positive (generatedMod J A) Y)
    (u : ℕ → X) (base : ∀ B ⊆ Y, Positive J B → ∃ x, ∀ V ∈ 𝓝 x, Positive J (B ∩ u ⁻¹' V)) :
    ∃ x, ∀ V ∈ 𝓝 x, Positive (generatedMod J A) (Y ∩ u ⁻¹' V) := by
  obtain ⟨x,_,hx⟩ := ha.generatedMod_cluster_in
    CountablyCompactSpace.isCountablyCompact_univ hy u (fun B sub pos => by
      obtain ⟨x,hx⟩ := base B sub pos
      exact ⟨x,mem_univ _,hx⟩)
  exact ⟨x,hx⟩

theorem ADMod.generatedMod_converges (ha : ADMod J A) (hj : Admissible J)
    (hp : PositivePseudointersections J) (h : CountableUltraApprox X)
    (hy : Positive (generatedMod J A) Y) (u : ℕ → X)
    (base : ∀ B ⊆ Y, Positive J B → ∃ x, ∀ V ∈ 𝓝 x, Positive J (B ∩ u ⁻¹' V)) :
    ∃ Z ⊆ Y, Positive (generatedMod J A) Z ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  have proper : (generatedMod J A).IsProper :=
    fun small => hy ((generatedMod J A).subset_small small fun _ _ => trivial)
  obtain ⟨x,hx⟩ := ha.generatedMod_cluster hy u base
  obtain ⟨Z,sub,pos,conv⟩ := positive_converges_of_cluster (generatedMod_admissible hj proper)
    (ha.generatedMod_pPlus hj hp) h hx
  exact ⟨Z,sub,pos,x,conv⟩

theorem infinite_visits_on (u : ℕ → X) {B : Set ℕ} (inf : B.Infinite) :
    ∃ x, ∀ V ∈ 𝓝 x, (B ∩ u ⁻¹' V).Infinite := by
  let e : ℕ ↪ B := inf.natEmbedding B
  obtain ⟨x,hx⟩ := infinite_visits fun i => u (e i).val
  have inj : Function.Injective (fun i => (e i).val) :=
    Subtype.val_injective.comp e.injective
  refine ⟨x,fun V hV fin => hx V hV ?_⟩
  exact (fin.preimage inj.injOn).subset fun i hi => ⟨(e i).property,hi⟩

/-- The ordinary almost disjoint case, with arbitrary old family. -/
theorem ordinary_positive_converges (ha : ADFamily A) (h : CountableUltraApprox X)
    (hy : Positive (generatedIdeal A) Y) (u : ℕ → X) :
    ∃ Z ⊆ Y, Positive (generatedIdeal A) Z ∧ ∃ x, ∀ V ∈ 𝓝 x, AlmostSubset Z (u ⁻¹' V) := by
  have hj : Admissible (PcfProject.Ideal.finiteSet ℕ) :=
    ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  rw [← generatedMod_fin] at hy ⊢
  exact ((adMod_fin _).mpr ha).generatedMod_converges hj
    finiteSet_presentation.fsigma.positivePseudointersections h hy u
    (fun _ _ inf => infinite_visits_on u inf)

end InfinitaryCombinatorics.MADTheory
