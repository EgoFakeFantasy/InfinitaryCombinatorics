import InfinitaryCombinatorics.MAD.ClosedCrowded
import InfinitaryCombinatorics.MAD.SupportAvoidCover
import InfinitaryCombinatorics.MAD.SupportColors
import InfinitaryCombinatorics.MAD.SupportSparse
import Mathlib.Topology.MetricSpace.Completion

/-!
# A closed crowded set from a small cover

In the completion, embed Cantor space so that its eventually zero
sequences land in a given preperfect set. A sparse closed subtree
avoids every member of a small cover on all its infinite supports.
Its trace in the original space is closed, countable and crowded.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Filter Topology
open UniformSpace (Completion)
open scoped Topology

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {D : Set P} {e : P → Q}

private theorem image_preperfect (hd : Preperfect D)
    (he : Continuous e) (inj : Function.Injective e) : Preperfect (e '' D) := by
  rw [preperfect_iff_nhds]
  rintro _ ⟨x,hx,rfl⟩ U hu
  obtain ⟨y,⟨hy,mem⟩,ne⟩ := preperfect_iff_nhds.mp hd x hx _ (he.continuousAt hu)
  exact ⟨e y,⟨hy,mem_image_of_mem _ mem⟩,fun h => ne (inj h)⟩

private theorem reflect_preperfect (he : IsEmbedding e) (hd : Preperfect (e '' D)) :
    Preperfect D := by
  rw [preperfect_iff_nhds]
  intro x hx U hu
  rw [he.toIsInducing.nhds_eq_comap] at hu
  obtain ⟨V,hv,sub⟩ := mem_comap.mp hu
  obtain ⟨_,⟨hy,⟨y,mem,rfl⟩⟩,ne⟩ :=
    preperfect_iff_nhds.mp hd (e x) (mem_image_of_mem _ hx) V hv
  exact ⟨y,⟨sub hy,mem⟩,fun h => ne (congrArg e h)⟩

/-- Extend a relative Fσ set to the ambient space. -/
theorem IsFσSet.extend {B : Set P} (hb : IsFσSet B) (he : IsEmbedding e) :
    ∃ C, IsFσSet C ∧ e ⁻¹' C = B := by
  obtain ⟨D,hD,rfl⟩ := hb
  refine ⟨⋃ n, closure (e '' D n),⟨_,fun _ => isClosed_closure,rfl⟩,?_⟩
  rw [preimage_iUnion]
  exact iUnion_congr fun n =>
    (he.closure_eq_preimage_closure_image _).symm.trans (hD n).closure_eq

private theorem sparse_trace {I : Type} (C : I → Set P) (size : #I < dominatingNumber)
    (cover : ∀ p, ∃ i, p ∈ C i) (hf : ∀ i, IsFσSet (C i))
    (trace : ∀ i, (D ∩ C i).Finite)
    (he : IsEmbedding e) {d : (ℕ → Bool) → Q} (hd : Continuous d)
    (inj : Function.Injective d) (into : MapsTo d FiniteOnes (e '' D)) :
    ∃ K : Set (ℕ → Bool), IsCompact K ∧ (K ∩ FiniteOnes).Nonempty ∧
      Preperfect (K ∩ FiniteOnes) ∧ e '' (e ⁻¹' (d '' K)) = d '' (K ∩ FiniteOnes) := by
  choose B hB eq using fun i => (hf i).extend he
  let R (i : I) := d ⁻¹' B i
  have reg (i : I) : IsFσSet (R i) := by
    obtain ⟨H,hc,h⟩ := hB i
    refine ⟨fun n => d ⁻¹' H n,fun n => (hc n).preimage hd,?_⟩
    unfold R
    rw [h,preimage_iUnion]
  have thin (i : I) : (R i ∩ FiniteOnes).Finite := by
    apply ((trace i).image e).of_injOn (f := d) _ inj.injOn
    intro x hx
    obtain ⟨p,hp,m⟩ := into hx.2
    refine ⟨p,⟨hp,?_⟩,m⟩
    rw [← eq i,mem_preimage,m]
    exact hx.1
  obtain ⟨h,avoid⟩ := exists_gap_bound_avoiding R size reg thin
  obtain ⟨K,hK,ne,perf,bnd⟩ := exists_sparse_cantor h
  refine ⟨K,hK,ne,perf,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,⟨x,hx,hxp⟩,rfl⟩
    refine ⟨x,⟨hx,?_⟩,hxp⟩
    by_contra hin
    let y : {u : ℕ → Bool // {n | u n = true}.Infinite} := ⟨x,hin⟩
    obtain ⟨i,hi⟩ := cover p
    apply avoid y (bnd y hx) i
    change d x ∈ B i
    rw [hxp]
    exact (show p ∈ e ⁻¹' B i from (eq i).symm ▸ hi)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,_,m⟩ := into hx.2
    exact ⟨p,⟨x,hx.1,m.symm⟩,m⟩

/-- A completely Baire metrizable space has no such cover.
This construction needs no definability of the crowded set D. -/
theorem exists_closed_crowded_of_small_cover [TopologicalSpace.MetrizableSpace P]
    (ne : D.Nonempty) (hD : Preperfect D)
    {I : Type} (C : I → Set P) (size : #I < dominatingNumber)
    (cover : ∀ p, ∃ i, p ∈ C i) (hf : ∀ i, IsFσSet (C i))
    (trace : ∀ i, (D ∩ C i).Finite) :
    ∃ W ⊆ D, IsClosed W ∧ W.Countable ∧ W.Nonempty ∧ Preperfect W := by
  let := TopologicalSpace.metrizableSpaceMetric P
  let e : P → Completion P := fun p => ↑p
  have he : IsEmbedding e := UniformSpace.Completion.coe_isometry.isEmbedding
  obtain ⟨d,hd,inj,into⟩ := SupportColors.tree (image_preperfect hD he.continuous he.injective)
    (ne.image e)
  obtain ⟨K,hK,hn,hp,eq⟩ := sparse_trace C size cover hf trace he hd inj (fun x => into x)
  let W := e ⁻¹' (d '' K)
  have sub : W ⊆ D := by
    intro p m
    have l : e p ∈ d '' (K ∩ FiniteOnes) := eq ▸ mem_image_of_mem e m
    obtain ⟨x,hx,u⟩ := l
    obtain ⟨y,hy,ey⟩ := into x hx.2
    exact he.injective (ey.trans u) ▸ hy
  refine ⟨W,sub,(hK.image hd).isClosed.preimage he.continuous,?_,?_,?_⟩
  · have c := (countable_finiteOnes.mono (inter_subset_right (s := K))).image d
    rw [← eq] at c
    exact (c.preimage he.injective).mono (fun x hx => mem_image_of_mem e hx)
  · exact Set.image_nonempty.mp (eq.symm ▸ (hn.image d) : (e '' W).Nonempty)
  · apply reflect_preperfect he
    unfold W
    rw [eq]
    exact image_preperfect hp hd inj

end InfinitaryCombinatorics.MADTheory
