import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Perfect

/-!
# Isolated points in countable closed sets

Every nonempty countable closed subspace of a completely Baire T₁ space
has an isolated point. This property passes to closed subspaces and is
preserved by taking a product with a compact Hausdorff space.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set TopologicalSpace
open scoped Topology

def ScatteredCountableClosed (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → D.Countable → D.Nonempty → ¬ Preperfect D

namespace ScatteredCountableClosed

variable {X : Type} [TopologicalSpace X]

/-- Apply the Baire category theorem to the singleton cover of the closed subspace. -/
theorem of_closed_baire [T1Space X]
    (h : ∀ D : Set X, IsClosed D → BaireSpace D) : ScatteredCountableClosed X := by
  intro D hd hc hn hp
  let _ : BaireSpace D := h D hd
  let _ : Countable D := hc.to_subtype
  let _ : Nonempty D := ⟨⟨hn.some,hn.some_mem⟩⟩
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : D => {x})
    (fun _ => isClosed_singleton)
    (eq_univ_iff_forall.mpr fun z => mem_iUnion.mpr ⟨z,mem_singleton z⟩)
  obtain ⟨U,ho,e⟩ := isOpen_induced_iff.mp
    (show IsOpen (interior ({x} : Set D)) from isOpen_interior)
  have unique (z : D) (hz : z.val ∈ U) : z = x := by
    have hm : z ∈ (Subtype.val : D → X) ⁻¹' U := hz
    rw [e] at hm
    exact interior_subset hm
  rw [← e] at hy
  obtain ⟨z,⟨hz,hzD⟩,ne⟩ := preperfect_iff_nhds.mp hp y.val y.property _ (ho.mem_nhds hy)
  exact ne (congrArg Subtype.val ((unique ⟨z,hzD⟩ hz).trans (unique y hy).symm))

theorem polish (P : Type) [TopologicalSpace P] [PolishSpace P] :
    ScatteredCountableClosed P := by
  apply of_closed_baire
  intro D hd
  let _ : PolishSpace D := hd.polishSpace
  infer_instance

theorem compact (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    ScatteredCountableClosed K := by
  apply of_closed_baire
  intro D hd
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hd.isCompact
  infer_instance

/-- The inclusion of a closed subspace takes a closed crowded set to one in the ambient space. -/
theorem closed (h : ScatteredCountableClosed X) {C : Set X} (hc : IsClosed C) :
    ScatteredCountableClosed C := by
  intro D hd count ne hp
  apply h _ (hc.isClosedMap_subtypeVal D hd) (count.image _) (ne.image _)
  rw [preperfect_iff_nhds]
  rintro _ ⟨x,hx,rfl⟩ U hU
  have hv : (Subtype.val : C → X) ⁻¹' U ∈ 𝓝 x := continuous_subtypeVal.continuousAt hU
  obtain ⟨y,⟨hy,hyD⟩,diff⟩ := preperfect_iff_nhds.mp hp x hx _ hv
  exact ⟨y.val,⟨hy,mem_image_of_mem _ hyD⟩,fun e => diff (Subtype.ext e)⟩

/-- The projection is closed by compactness. If a point of the projection
were isolated, the crowding of the original set would persist in its fiber. -/
theorem prod_of_compact (h : ScatteredCountableClosed X)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (hk : ScatteredCountableClosed K) :
    ScatteredCountableClosed (X × K) := by
  intro D hd count ne hp
  apply h _ (isClosedMap_fst_of_compactSpace D hd) (count.image Prod.fst) (ne.image Prod.fst)
  rw [preperfect_iff_nhds]
  rintro _ ⟨⟨p,k⟩,hpk,rfl⟩ U hU
  by_contra isolated
  let F := (Prod.mk p : K → X × K) ⁻¹' D
  have closedF : IsClosed F := hd.preimage (Continuous.prodMk_right p)
  have subF : F ⊆ Prod.snd '' D := fun z hz => ⟨(p,z),hz,rfl⟩
  have countF : F.Countable := (count.image Prod.snd).mono subF
  apply hk F closedF countF ⟨k,hpk⟩
  rw [preperfect_iff_nhds]
  intro z hz V hV
  obtain ⟨⟨y,t⟩,⟨⟨hy,ht⟩,hm⟩,diff⟩ :=
    preperfect_iff_nhds.mp hp (p,z) hz _ (prod_mem_nhds hU hV)
  have e : y = p := Classical.byContradiction fun n =>
    isolated ⟨y,⟨hy,⟨(y,t),hm,rfl⟩⟩,n⟩
  subst y
  exact ⟨t,⟨ht,hm⟩,fun he => diff (congrArg (Prod.mk p) he)⟩

theorem prod_compact (h : ScatteredCountableClosed X)
    (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    ScatteredCountableClosed (X × K) :=
  h.prod_of_compact (compact K)

end ScatteredCountableClosed
end InfinitaryCombinatorics.MADTheory
