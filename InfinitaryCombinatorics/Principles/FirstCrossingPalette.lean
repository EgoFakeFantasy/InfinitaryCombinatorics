import InfinitaryCombinatorics.Principles.StationaryRefinement

/-!
# A palette splitting many stationary sets at once

Fix a short cofinal enumeration below every point of a successor
cardinal. Each candidate uses one threshold and one specified first
crossing value per domain and color. The enumerations are independent
of all the stationary sets to be split.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF SetIdeal
universe u

theorem stationary_simultaneous_palette {ν : Cardinal.{u}} (hn : ℵ₀ ≤ ν)
    (A I : Type u) [Nonempty I] (few : #A < Order.succ ν) (hi : #I ≤ Order.succ ν) :
    ∃ C : Set (Point (Order.succ ν) → I),
      #C ≤ max (Order.succ ν) ((Order.succ ν) ^ #(A × I)) ∧
      ∀ T : A → Set (Point (Order.succ ν)), (∀ i, Stationary (T i)) →
        ∃ c ∈ C, ∀ i j, Stationary {k ∈ T i | c k = j} := by
  classical
  let X := Point (Order.succ ν)
  have ht := isRegular_succ hn
  have hu := hn.trans_lt (Order.lt_succ ν)
  have hc := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht hu
  let J := PcfProject.nonstationaryIdeal X hc
  have small (x : X) : #(Iic x) < Order.cof X :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)
  have column (δ : X) : ∃ g : Point ν → X, ∀ a < δ, ∃ k, a ≤ g k ∧ g k < δ := by
    have le : #(Iio δ) ≤ ν := Order.lt_succ_iff.mp (lt_ord.mp (Ordinal.typein_lt_self δ))
    obtain ⟨e⟩ : Nonempty (Iio δ ↪ Point ν) := le.trans_eq (mk_ord_toType _).symm
    refine ⟨Function.extend e Subtype.val (fun _ => δ),fun a ha => ?_⟩
    refine ⟨e ⟨a,ha⟩,?_⟩
    rw [e.injective.extend_apply]
    exact ⟨le_rfl,ha⟩
  choose f cross using column
  let color (q : X × (A × I → X)) (x : X) : I :=
    if h : ∃ z : A × I, FirstCrossing (f x) x q.1 (q.2 z) then h.choose.2
    else Classical.choice ‹Nonempty I›
  refine ⟨range color,?_,?_⟩
  · refine mk_range_le.trans ?_
    simp only [X,Point,mk_prod,mk_arrow,Cardinal.lift_id,mk_ord_toType]
    exact mul_le_of_le (hu.le.trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)
  intro T stat
  obtain ⟨p,_,_,pos,a,e,_,eq⟩ := disjoint_crossing_refinement ht few
    ((mk_ord_toType _).trans_lt (Order.lt_succ ν)) (fun _ => J)
    (fun _ => Stationary.ns_normal hc small) (fun _ => point_ns_bounded ht) T
    (fun i => (Stationary.positive_iff hc _).mpr (stat i)) f (fun _ x _ => cross x)
  obtain ⟨u⟩ : Nonempty (I ↪ X) := hi.trans_eq (mk_ord_toType _).symm
  let code (z : A × I) := e (z.1,u z.2)
  have inj : Function.Injective code := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have pair := Prod.mk.inj (e.injective h)
    exact Prod.ext pair.1 (u.injective pair.2)
  refine ⟨color (a,code),mem_range_self _,?_⟩
  intro i j
  apply ((Stationary.positive_iff hc _).mp (pos (i,u j))).mono
  intro x hx
  rw [eq] at hx
  have found : ∃ z : A × I, FirstCrossing (f x) x a (code z) := ⟨(i,j),hx.2⟩
  have same : found.choose = (i,j) := inj (found.choose_spec.unique hx.2)
  refine ⟨hx.1,?_⟩
  simp only [color,dite_eq_left found,same]

end InfinitaryCombinatorics
