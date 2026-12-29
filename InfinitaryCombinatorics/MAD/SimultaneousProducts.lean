import InfinitaryCombinatorics.Foundations.AlmostContainment
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

/-!
# A common subsequence for a family of small products

When the number of products is below the cofinality of the size bound,
all their factors fit into one product. Each sequence is fixed before
the common subsequence is chosen.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Filter Topology

/-- Sequential compactness of all products of fewer than κ spaces satisfying P. -/
def SmallProductsSeqCompact (P : ∀ X : Type, TopologicalSpace X → Prop)
    (κ : Cardinal.{0}) : Prop :=
  ∀ (ι : Type) (X : ι → Type) [t : ∀ i, TopologicalSpace (X i)],
    #ι < κ → (∀ i, P (X i) (t i)) → SeqCompactSpace (∀ i, X i)

/-- A single infinite index set gives convergence in each prescribed product.
This works for singular κ and arbitrary topologies on the factors. -/
theorem SmallProductsSeqCompact.simultaneous
    {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}} {B : Type}
    (prod : SmallProductsSeqCompact P κ) (small : #B < κ.ord.cof)
    (ι : B → Type) (X : ∀ b, ι b → Type) [t : ∀ b i, TopologicalSpace (X b i)]
    (card : ∀ b, #(ι b) < κ) (valid : ∀ b i, P (X b i) (t b i))
    (v : ∀ b, ℕ → ∀ i, X b i) :
    ∃ Y : Set ℕ, Y.Infinite ∧ ∀ b, ∃ x : ∀ i, X b i,
      ∀ V ∈ 𝓝 x, AlmostSubset Y (v b ⁻¹' V) := by
  rcases isEmpty_or_nonempty B with hB | ne
  · exact ⟨Set.univ,infinite_univ,fun b => isEmptyElim b⟩
  have one : 1 ≤ #B := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ne)
  have big : ℵ₀ ≤ κ :=
    (Ordinal.aleph0_le_cof_iff.mpr (one.trans_lt small)).trans (Ordinal.cof_ord_le _)
  have total : #(Sigma ι) < κ := by
    rw [mk_sigma]
    exact (sum_le_mk_mul_iSup _).trans_lt (mul_lt_of_lt big
      (small.trans_le (Ordinal.cof_ord_le _)) (iSup_lt_of_lt_cof_ord small card))
  let Z (j : Sigma ι) := X j.1 j.2
  let : ∀ j : Sigma ι, TopologicalSpace (Z j) := fun j => t j.1 j.2
  have : SeqCompactSpace (∀ j, Z j) :=
    prod (Sigma ι) Z total (fun j => valid j.1 j.2)
  let w (n : ℕ) (j : Sigma ι) : Z j := v j.1 n j.2
  obtain ⟨x,e,mono,lim⟩ := SeqCompactSpace.tendsto_subseq w
  refine ⟨range e,infinite_range_of_injective mono.injective,fun b => ?_⟩
  let z (i : ι b) : X b i := x ⟨b,i⟩
  have conv : Tendsto (v b ∘ e) atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp lim ⟨b,i⟩
  refine ⟨z,fun V hv => ?_⟩
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp (tendsto_def.mp conv V hv)
  apply ((finite_Iio N).image e).subset
  rintro _ ⟨⟨n,rfl⟩,miss⟩
  exact ⟨n,lt_of_not_ge (fun le => miss (hN n le)),rfl⟩

end InfinitaryCombinatorics.MADTheory
