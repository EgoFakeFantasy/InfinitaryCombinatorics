import InfinitaryCombinatorics.Principles.StationaryColors

/-!
# Transferring palettes to stationary sets

On a row of the Ulam matrix, give an entire column the color of its
index. For each stationary set, the successful column indices of some
row have full cardinality. A single palette member on those indices
therefore supplies stationary witnesses for every color.
-/

namespace InfinitaryCombinatorics
open Set Cardinal
open scoped Ordinal
universe u

theorem stationary_color_transfer {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {ν : Cardinal.{u}} (hn : ℵ₀ ≤ ν) (hx : typeLT X = (Order.succ ν).ord)
    {I : Type u} [Nonempty I] {D : Set (X → I)} (ds : #D ≤ #X)
    (palette : ∀ s : Set X, #s = #X → ∃ c ∈ D, ∀ i : I, ∃ x ∈ s, c x = i) :
    ∃ C : Set (X → I), #C ≤ #X ∧ ∀ s : Set X, Stationary s →
      ∃ c ∈ C, ∀ i, Stationary {x ∈ s | c x = i} := by
  classical
  obtain ⟨U,dis,hit⟩ := ulam_stationary_matrix hn hx
  let color (a : ν.ord.ToType × D) (x : X) : I :=
    if h : ∃ j, x ∈ U a.1 j then a.2.val h.choose else Classical.choice inferInstance
  have keep (a : ν.ord.ToType × D) (j : X) {x : X} (m : x ∈ U a.1 j) :
      color a x = a.2.val j := by
    have found : ∃ k, x ∈ U a.1 k := ⟨j,m⟩
    unfold color
    rw [dite_eq_left found]
    apply congrArg a.2.val
    by_contra ne
    exact disjoint_left.mp (dis a.1 ne) found.choose_spec m
  refine ⟨range color,mk_range_le.trans ?_,?_⟩
  · have size : #X = Order.succ ν := by simpa using congrArg Ordinal.card hx
    have base : ν ≤ #X := (Order.lt_succ ν).le.trans_eq size.symm
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
    exact Cardinal.mul_le_of_le (hn.trans base) base ds
  intro s hs
  obtain ⟨row,full⟩ := hit s hs
  obtain ⟨d,hd,onto⟩ := palette {j | Stationary (s ∩ U row j)} full
  let a : ν.ord.ToType × D := (row,⟨d,hd⟩)
  refine ⟨color a,mem_range_self a,fun i => ?_⟩
  obtain ⟨j,hj,eq⟩ := onto i
  have stat : Stationary (s ∩ U row j) := hj
  exact stat.mono fun _ m => ⟨m.1,(keep a j m.2).trans eq⟩

end InfinitaryCombinatorics
