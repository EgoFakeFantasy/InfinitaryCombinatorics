import InfinitaryCombinatorics.Principles.FirstCrossing
import InfinitaryCombinatorics.PCF.DiagonalCovering

/-!
# Disjoint refinements of prescribed stationary families

There may be more requests than the cofinality of each row. It is
enough that the number of requests and the common bound on row
cofinalities are both strictly below the ambient regular cardinal.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u
variable {κ τ : Cardinal.{u}} {ι : Type u}

theorem SetIdeal.disjoint_refinement_bounded_cofinality
    (ht : τ.IsRegular) (gap : κ < τ) (few : #ι < τ)
    (J : ι → SetIdeal (Point τ)) (normal : ∀ i, SetIdeal.Normal (J i))
    (bounded : ∀ i a, (J i).Small (· ∈ Iic a)) {S : ι → Set (Point τ)}
    (pos : ∀ i, Positive (J i) (S i)) (cof : ∀ i, ∀ δ ∈ S i, Order.cof (Iio δ) ≤ κ) :
    ∃ p : ι × Point τ → Set (Point τ), (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧
      ∀ r : ι × Point τ, Positive (J r.1) (p r) := by
  classical
  have : Nonempty (Point τ) := point_nonempty ht
  have column (δ : Point τ) (hδ : δ ∈ ⋃ i, S i) :
      ∃ g : Point κ → Point τ, ∀ a < δ, ∃ k, a ≤ g k ∧ g k < δ := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hδ
    obtain ⟨U,hU,hu⟩ := Order.exists_cof_eq (Iio δ)
    obtain ⟨e⟩ : Nonempty (U ↪ Point κ) :=
      hu.le.trans ((cof i δ hi).trans_eq (mk_ord_toType _).symm)
    refine ⟨Function.extend e (fun x : U => x.val.val) (fun _ => δ),fun a ha => ?_⟩
    obtain ⟨x,hx,l⟩ := hU ⟨a,ha⟩
    refine ⟨e ⟨x,hx⟩,?_⟩
    rw [e.injective.extend_apply]
    exact ⟨l,x.property⟩
  choose! f cross using column
  obtain ⟨p,sub,apart,positive,_⟩ := disjoint_crossing_refinement ht few
    ((mk_ord_toType _).trans_lt gap) J normal bounded S pos f
    (fun i δ hδ => cross δ (mem_iUnion.mpr ⟨i,hδ⟩))
  exact ⟨p,sub,apart,positive⟩

/-- Repeated or overlapping stationary sets are allowed. Every pair of
distinct request/label pairs receives disjoint stationary subsets. -/
theorem Stationary.disjoint_refinement (ht : τ.IsRegular) (hu : ℵ₀ < τ)
    (gap : κ < τ) (few : #ι < τ) {S : ι → Set (Point τ)}
    (hs : ∀ i, Stationary (S i)) (cof : ∀ i, ∀ δ ∈ S i, Order.cof (Iio δ) ≤ κ) :
    ∃ p : ι × Point τ → Set (Point τ), (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧ ∀ r, Stationary (p r) := by
  have hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht hu
  have small (x : Point τ) : #(Iic x) < Order.cof (Point τ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  let J := PcfProject.nonstationaryIdeal (Point τ) hc
  obtain ⟨p,sub,apart,pos⟩ := disjoint_refinement_bounded_cofinality ht gap few
    (fun _ => J) (fun _ => Stationary.ns_normal hc small) (fun _ => point_ns_bounded ht)
    (fun i => (Stationary.positive_iff hc _).mpr (hs i)) cof
  exact ⟨p,sub,apart,fun r => (Stationary.positive_iff hc _).mp (pos r)⟩

/-- At a successor the bound on the row cofinalities is automatic. -/
theorem Stationary.disjoint_refinement_successor (hk : ℵ₀ ≤ κ) (few : #ι ≤ κ)
    {S : ι → Set (Point (Order.succ κ))} (hs : ∀ i, Stationary (S i)) :
    ∃ p : ι × Point (Order.succ κ) → Set (Point (Order.succ κ)), (∀ r, p r ⊆ S r.1) ∧
      Pairwise (fun r t => Disjoint (p r) (p t)) ∧ ∀ r, Stationary (p r) := by
  apply Stationary.disjoint_refinement (isRegular_succ hk) (hk.trans_lt (Order.lt_succ _))
    (Order.lt_succ κ) (few.trans_lt (Order.lt_succ _)) hs
  intro i δ _
  exact (Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp
    (lt_ord.mp (Ordinal.typein_lt_self δ)))

end InfinitaryCombinatorics
