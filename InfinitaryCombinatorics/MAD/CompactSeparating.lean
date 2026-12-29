import InfinitaryCombinatorics.MAD.ProductNumbers
import Mathlib.Topology.Separation.Hausdorff

/-!
# Compact witnesses for the product threshold σ_K

A point-separating family gives a closed embedding into the product.
Thus a sequence witnessing failure in the domain still witnesses failure
after applying every map simultaneously.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Filter Topology TopologicalSpace

theorem seqCompactSpace_of_closed_embedding {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [SeqCompactSpace Y] {f : X → Y} (emb : IsClosedEmbedding f) :
    SeqCompactSpace X := by
  constructor
  intro u _
  obtain ⟨y,e,mono,lim⟩ := SeqCompactSpace.tendsto_subseq (f ∘ u)
  obtain ⟨x,rfl⟩ := emb.isClosed_range.mem_of_tendsto lim
    (Eventually.of_forall fun n => mem_range_self (f := f) (u (e n)))
  exact ⟨x,mem_univ _,e,mono,emb.tendsto_nhds_iff.mpr lim⟩

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X]

/-- Compactness of the source and the point-separating maps already imply
the Hausdorff property of the source. -/
theorem sigmaK_le_of_separating_maps (bad : ¬ SeqCompactSpace X) (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] [∀ i, FirstCountableTopology (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)]
    (f : ∀ i, X → Y i) (cont : ∀ i, Continuous (f i))
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y) :
    sigmaK ≤ #ι := by
  let F (x : X) (i : ι) := f i x
  have inj : Function.Injective F := fun x y h => sep x y (congrFun h)
  have hF : Continuous F := continuous_pi fun i => cont i
  have emb : IsClosedEmbedding F := hF.isClosedEmbedding inj
  apply le_of_not_gt
  intro small
  have prod : SmallProductsSeqCompact FirstCountableCompactT2 sigmaK :=
    smallProductsSeqCompact_iff_le_sigmaK.mpr le_rfl
  have : SeqCompactSpace (∀ i, Y i) :=
    prod ι Y small (fun _ => ⟨inferInstance,inferInstance,inferInstance⟩)
  exact bad (seqCompactSpace_of_closed_embedding emb)

theorem sigma_eq_aleph_one_of_sigmaK_le (le : sigmaK ≤ ℵ₁) :
    sigma = ℵ₁ ∧ sigmaK = ℵ₁ :=
  ⟨le_antisymm (sigma_bounds.2.1.trans le) sigma_bounds.1,
    le_antisymm le (sigma_bounds.1.trans sigma_bounds.2.1)⟩

theorem sigma_eq_aleph_one_of_separating_maps (bad : ¬ SeqCompactSpace X) (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] [∀ i, FirstCountableTopology (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, T2Space (Y i)]
    (f : ∀ i, X → Y i) (cont : ∀ i, Continuous (f i))
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y) (size : #ι ≤ ℵ₁) :
    sigma = ℵ₁ ∧ sigmaK = ℵ₁ :=
  sigma_eq_aleph_one_of_sigmaK_le ((sigmaK_le_of_separating_maps bad Y f cont sep).trans size)

end InfinitaryCombinatorics.MADTheory
