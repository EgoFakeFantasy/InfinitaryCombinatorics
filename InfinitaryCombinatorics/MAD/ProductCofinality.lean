import InfinitaryCombinatorics.MAD.DenseProducts
import InfinitaryCombinatorics.MAD.ProductNumbers
import InfinitaryCombinatorics.Invariants.Cofinality

/-!
# Cofinality of the first failure of sequential compactness

A minimal failing product with more than one factor cannot be covered
by fewer than 𝔥 smaller subproducts. Decomposing its index type along
a cofinal family of initial segments gives the cofinality bound.

This is a non-strict lower bound by 𝔥. Since 𝔥 ≤ 𝔟, the strict gap
above 𝔟 used for uniform row lengths remains a separate hypothesis.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants TopologicalSpace

/-- Minimality is required only among the subproducts of this particular
product. No closure condition on a class of spaces is needed. -/
theorem distributivity_le_cof_of_minimal_product {ι : Type} (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] (big : 1 < #ι) (bad : ¬ SeqCompactSpace (∀ i, X i))
    (minimal : ∀ D : Set ι, #D < #ι → SeqCompactSpace (∀ j : D, X j.val)) :
    distributivityNumber ≤ (#ι).ord.cof := by
  have many : distributivityNumber ≤ #ι := by
    refine le_of_not_gt fun few => bad (seqCompactSpace_of_small_cover X
      (fun i : ι => {i}) few (fun i => ⟨i,mem_singleton i⟩) ?_)
    exact fun i => minimal {i} (by rwa [mk_singleton])
  obtain ⟨S,card,D,lt,cover⟩ := Relational.small_pieces
    (F := (univ : Set ι)) (κ := #ι) (by simp) (distributivity_regular.aleph0_le.trans many)
  exact le_of_not_gt fun low => bad (seqCompactSpace_of_small_cover X D
    (card.trans_lt low) (fun i => cover i (mem_univ _)) (fun b => minimal (D b) (lt b)))

section Threshold

variable {P : ∀ X : Type, TopologicalSpace X → Prop} {κ : Cardinal.{0}}

/-- The hypothesis at κ is an actual counterexample. The hypothesis
below κ concerns all smaller products drawn from the same class. -/
theorem SmallProductsSeqCompact.distributivity_le_cof (prod : SmallProductsSeqCompact P κ)
    (failure : κ ∈ seqProductFailureSizes P) (big : 1 < κ) :
    distributivityNumber ≤ κ.ord.cof := by
  obtain ⟨ι,X,t,eq,good,bad⟩ := failure
  let : ∀ i, TopologicalSpace (X i) := t
  rw [← eq]
  apply distributivity_le_cof_of_minimal_product X (by rwa [eq]) bad
  intro D small
  exact prod D (fun j => X j.val) (small.trans_eq eq) (fun j => good j.val)

/-- For unrestricted factor classes the first failure may already be
a one-factor product. The empty product can never witness failure. -/
theorem seqCompactProductNumber_eq_one_or_distributivity_le_cof
    (ex : (seqProductFailureSizes P).Nonempty) :
    seqCompactProductNumber P = 1 ∨
      distributivityNumber ≤ (seqCompactProductNumber P).ord.cof := by
  have failure := seqCompactProductNumber_attained ex
  rcases lt_or_ge 1 (seqCompactProductNumber P) with big | le
  · exact Or.inr (((smallProductsSeqCompact_iff_le ex).mpr le_rfl).distributivity_le_cof
      failure big)
  obtain ⟨ι,X,t,eq,_,bad⟩ := failure
  let : ∀ i, TopologicalSpace (X i) := t
  rcases isEmpty_or_nonempty ι with empty | ne
  · exfalso
    apply bad
    constructor
    intro u _
    exact ⟨u 0,mem_univ _,id,strictMono_id,tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  have one : 1 ≤ #ι := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ne)
  exact Or.inl (le_antisymm le (one.trans_eq eq))

/-- If each permitted factor is sequentially compact, the exception
cannot occur. The class need not contain Bool. -/
theorem distributivity_le_cof_seqCompactProductNumber
    (ex : (seqProductFailureSizes P).Nonempty)
    (factor : ∀ (X : Type) [t : TopologicalSpace X], P X t → SeqCompactSpace X) :
    distributivityNumber ≤ (seqCompactProductNumber P).ord.cof := by
  have below : SmallProductsSeqCompact P distributivityNumber := by
    intro ι X t small good
    exact smallProductsSeqCompact_distributivityNumber ι X small
      (fun i => factor (X i) (good i))
  have big := (one_lt_aleph0.trans_le distributivity_regular.aleph0_le).trans_le
    ((smallProductsSeqCompact_iff_le ex).mp below)
  exact ((smallProductsSeqCompact_iff_le ex).mpr le_rfl).distributivity_le_cof
    (seqCompactProductNumber_attained ex) big

end Threshold

theorem distributivity_le_cof_sigma : distributivityNumber ≤ sigma.ord.cof :=
  (smallProductsSeqCompact_iff_le_sigma.mpr le_rfl).distributivity_le_cof
    sigma_attained (one_lt_aleph0.trans (aleph_one_le_iff.mp sigma_bounds.1))

theorem distributivity_le_cof_sigmaK : distributivityNumber ≤ sigmaK.ord.cof :=
  (smallProductsSeqCompact_iff_le_sigmaK.mpr le_rfl).distributivity_le_cof
    sigmaK_attained (one_lt_aleph0.trans
      (aleph_one_le_iff.mp (sigma_bounds.1.trans sigma_bounds.2.1)))

theorem distributivity_le_cof_splittingNumber :
    distributivityNumber ≤ R0.splittingNumber.ord.cof :=
  smallProductsSeqCompact_splittingNumber.distributivity_le_cof
    (splittingNumber_mem_seqProductFailureSizes
      (P := fun X t => @CompactSpace X t ∧ @SecondCountableTopology X t)
      ⟨inferInstance,inferInstance⟩)
    (one_lt_aleph0.trans aleph0_lt_splittingNumber)

/-- An upper bound at an aleph of small limit cofinality is strict. -/
theorem sigma_lt_aleph_of_small_cof {ξ : Ordinal.{0}} (hl : Order.IsSuccLimit ξ)
    (low : ξ.cof < distributivityNumber) (le : sigma ≤ ℵ_ ξ) : sigma < ℵ_ ξ := by
  refine lt_of_le_of_ne le fun eq => ?_
  have lower := distributivity_le_cof_sigma
  rw [eq,ord_aleph,Ordinal.cof_omega hl] at lower
  exact low.not_ge lower

theorem sigma_lt_aleph_omega_of_le (le : sigma ≤ ℵ_ Ordinal.omega0) :
    sigma < ℵ_ Ordinal.omega0 := by
  refine sigma_lt_aleph_of_small_cof Ordinal.isSuccLimit_omega0 ?_ le
  rw [← ord_aleph0]
  exact (Ordinal.cof_ord_le _).trans_lt ((aleph_one_le_iff.mp pseudo_bounds.1).trans_le
    (tower_bounds.1.trans tower_bounds.2))

end InfinitaryCombinatorics.MADTheory
