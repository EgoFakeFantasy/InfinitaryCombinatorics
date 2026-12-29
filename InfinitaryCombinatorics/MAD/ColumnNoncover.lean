import InfinitaryCombinatorics.MAD.ColumnSeparation
import InfinitaryCombinatorics.MAD.ProductsOnChains
import InfinitaryCombinatorics.MAD.SelectionCoverBound
import InfinitaryCombinatorics.MAD.TriangleTest

/-!
# Universal selection need not cover the ultrafilter remainder

For 𝔟 = ℵ₁ one can simultaneously miss every product of two free
ultrafilters and pass every positive selection test over an Fσ base.
The number of closed Gδ pieces is optimal under the same hypothesis.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal FreeUltra Cardinal Invariants

variable {ι : Type} {A : ι → ℕ → Set ℕ}

theorem NoWidthObstruction.select_shadow {θ : Cardinal.{0}}
    (none : NoWidthObstruction (fun i => chainPIdeal (A i)) θ) (s : Set ℕ) (hs : s.Infinite) :
    ∃ i, ∃ t ⊆ s, t.Infinite ∧ shadow t ⊆ chainLocus (A i) := by
  obtain ⟨t,sub,inf,i,h⟩ := component_density none hs
  exact ⟨i,t,sub,inf,shadow_subset_chainLocus.mpr h⟩

theorem NoWidthObstruction.dense_loci {θ : Cardinal.{0}}
    (none : NoWidthObstruction (fun i => chainPIdeal (A i)) θ) :
    Dense (⋃ i, chainLocus (A i)) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨q,hq⟩
  obtain ⟨s,mem,sub⟩ := local_basis ho hq
  obtain ⟨i,t,ts,inf,inc⟩ := none.select_shadow s (infinite (p := q) mem)
  obtain ⟨p,hp⟩ := nonempty_iff.mpr inf
  exact ⟨p,sub (shadow_subset.mpr (almostSubset_of_subset ts) hp),mem_iUnion.mpr ⟨i,inc hp⟩⟩

theorem NoWidthObstruction.size_of_noncover {θ : Cardinal.{0}}
    (none : NoWidthObstruction (fun i => chainPIdeal (A i)) θ)
    (miss : ∃ p : FreeUltra, ∀ i, p ∉ chainLocus (A i)) :
    pseudoIntersectionNumber ≤ #ι :=
  pseudoIntersectionNumber_le_of_missed_point (fun i => isClosed_chainLocus (A i))
    none.select_shadow miss

theorem selecting_noncover (hb : boundingNumber = ℵ₁) :
    ∃ D : ℕ ⊕ boundingNumber.ord.ToType → ℕ → Set ℕ,
      (∀ i, Antitone (D i) ∧ (chainLocus (D i)).Nonempty ∧
        IsClosed (chainLocus (D i)) ∧ IsGδ (chainLocus (D i))) ∧
      Pairwise (fun i j => Disjoint (chainLocus (D i)) (chainLocus (D j))) ∧
      Dense (⋃ i, chainLocus (D i)) ∧
      (∀ u v : FreeUltra, productPoint u v ∉ ⋃ i, chainLocus (D i)) ∧
      (¬ IsCountablyCompact (⋃ i, chainLocus (D i))) ∧
      (∀ θ, NoWidthObstruction (fun i => chainPIdeal (D i)) θ) ∧
      SelectsModuloFSigma (fun i => chainPIdeal (D i)) ∧
      (¬ ∀ g : ℕ → ℕ, Triangular.support.InjOn g →
        ∃ i, ∀ n, Positive Triangular.W (g ⁻¹' D i n)) := by
  obtain ⟨D,dec,levels,orth,select⟩ := exists_selecting_chains hb
  have ok := fun θ => (select.universal θ).noWidthObstruction orth
  have miss (u v : FreeUltra) : productPoint u v ∉ ⋃ i, chainLocus (D i) := by
    intro mem
    obtain ⟨i,hit⟩ := mem_iUnion.mp mem
    exact productPoint_notMem_chainLocus u v (A := D i) (fun n => (levels i n).2) hit
  refine ⟨D,fun i => ⟨dec i,chainLocus_nonempty (dec i) (fun n => (levels i n).1),
    isClosed_chainLocus _,isGδ_chainLocus _⟩,
    (orthogonalIdeals_chainPIdeal_iff D).mp orth,(ok 0).dense_loci,miss,?_,ok,select,?_⟩
  · intro hc
    obtain ⟨u,v,inU⟩ := exists_productPoint dec (ok 0).dense_loci hc
    exact miss u v inU
  intro test
  obtain ⟨i,hit⟩ := test id Function.injective_id.injOn
  exact hit 0 (levels i 0).2

/-- Under 𝔟 = ℵ₁ the example has as few pieces as any selection
system missing even one point. -/
theorem selecting_noncover_optimal (hb : boundingNumber = ℵ₁)
    {θ : Cardinal.{0}} (none : NoWidthObstruction (fun i => chainPIdeal (A i)) θ)
    (miss : ∃ p : FreeUltra, ∀ i, p ∉ chainLocus (A i)) :
    #(ℕ ⊕ boundingNumber.ord.ToType) ≤ #ι := by
  have eq : #(ℕ ⊕ boundingNumber.ord.ToType) = ℵ₁ := by
    simp only [mk_sum,lift_id,mk_nat,mk_ord_toType,hb]
    exact Cardinal.add_eq_right aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le
  exact eq.trans_le (pseudo_bounds.1.trans (none.size_of_noncover miss))

end InfinitaryCombinatorics.MADTheory
