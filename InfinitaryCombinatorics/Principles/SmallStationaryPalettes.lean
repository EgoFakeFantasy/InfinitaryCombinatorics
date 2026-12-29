import InfinitaryCombinatorics.Principles.InfiniteImagePalette
import InfinitaryCombinatorics.Principles.CountableSuccessorGuessing

/-!
# Stationary palettes below an ambient bound

First label the columns of each Ulam row. One row supplies a full set
of labels with stationary fibers. This lets the size of the second
palette exceed the row length, provided it stays below the ambient
cofinality in the guessing application.
-/

namespace InfinitaryCombinatorics
open Set Cardinal PCF Invariants SetIdeal
open scoped Ordinal
universe u
variable {X I : Type u} {ν κ : Cardinal.{u}}

/-- After detecting a full image, an arbitrary relabelling of the
smaller alphabet suffices. The exponent uses the alphabet size. -/
theorem regular_palette_transfer (reg : (#I).IsRegular) (hk : ℵ₀ ≤ κ)
    (hx : #X ≤ κ) (bound : 2 ^ #I ≤ κ) :
    ∃ C : Set (X → I), #C ≤ κ ∧ ∀ s : Set X, #I ≤ #s →
      ∃ c ∈ C, ∀ i, ∃ x ∈ s, c x = i := by
  obtain ⟨F,size,hit⟩ := regular_image_family reg hk hx
  let color (p : F × (I → I)) := p.2 ∘ p.1.val
  have small : #(F × (I → I)) ≤ κ := by
    simp only [mk_prod,mk_arrow,Cardinal.lift_id,power_self_eq reg.aleph0_le]
    exact Cardinal.mul_le_of_le hk size bound
  refine ⟨range color,mk_range_le.trans small,?_⟩
  intro s large
  obtain ⟨f,hf,live⟩ := hit s large
  obtain ⟨e⟩ := Cardinal.eq.mp (le_antisymm live (mk_set_le _))
  let read : I → I := Function.extend (fun y : f '' s => y.val) e.symm id
  have inj : Function.Injective (fun y : f '' s => y.val) := Subtype.val_injective
  have at_image (y : f '' s) : read y.val = e.symm y :=
    inj.extend_apply _ _ y
  refine ⟨color (⟨f,hf⟩,read),mem_range_self _,fun i => ?_⟩
  obtain ⟨x,hx,eq⟩ := (e i).property
  exact ⟨x,hx,(congrArg read eq).trans ((at_image (e i)).trans (e.symm_apply_apply i))⟩

section
variable [LinearOrder X] [WellFoundedLT X]

/-- Only ν different maps are needed to obtain a full-sized set of
stationary fiber labels on an arbitrary stationary subset of ν⁺. -/
theorem stationary_column_maps (hn : ℵ₀ ≤ ν) (hx : typeLT X = (Order.succ ν).ord) :
    ∃ label : Point ν → X → X, ∀ S : Set X, Stationary S →
      ∃ y, #{j | Stationary {x ∈ S | label y x = j}} = #X := by
  classical
  obtain ⟨U,dis,hit⟩ := ulam_stationary_matrix hn hx
  let label (y : Point ν) (x : X) :=
    if h : ∃ j, x ∈ U y j then h.choose else x
  refine ⟨label,fun S hs => ?_⟩
  obtain ⟨y,full⟩ := hit S hs
  refine ⟨y,le_antisymm (mk_set_le _) (full.ge.trans (mk_le_mk_of_subset ?_))⟩
  intro j hj
  change Stationary (S ∩ U y j) at hj
  change Stationary {x ∈ S | label y x = j}
  apply hj.mono
  intro x m
  have found : ∃ k, x ∈ U y k := ⟨j,m.2⟩
  refine ⟨m.1,?_⟩
  unfold label
  rw [dite_eq_left found]
  exact Classical.byContradiction fun ne => disjoint_left.mp (dis y ne) found.choose_spec m.2

theorem stationary_palette_of_bound (hn : ℵ₀ ≤ ν)
    (hx : typeLT X = (Order.succ ν).ord) (le : ν ≤ κ)
    {D : Set (X → I)} (ds : #D ≤ κ)
    (onto : ∀ s : Set X, #s = #X → ∃ c ∈ D, ∀ i, ∃ x ∈ s, c x = i) :
    ∃ C : Set (X → I), #C ≤ κ ∧ ∀ S : Set X, Stationary S →
      ∃ c ∈ C, ∀ i, Stationary {x ∈ S | c x = i} := by
  obtain ⟨label,hit⟩ := stationary_column_maps hn hx
  let color (p : Point ν × D) := p.2.val ∘ label p.1
  have small : #(Point ν × D) ≤ κ := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
    exact Cardinal.mul_le_of_le (hn.trans le) le ds
  refine ⟨range color,mk_range_le.trans small,?_⟩
  intro S hs
  obtain ⟨y,full⟩ := hit S hs
  obtain ⟨d,hd,all⟩ := onto _ full
  refine ⟨color (y,⟨d,hd⟩),mem_range_self _,fun i => ?_⟩
  obtain ⟨j,hj,eq⟩ := all i
  change Stationary {x ∈ S | label y x = j} at hj
  exact hj.mono fun _ h => ⟨h.1,(congrArg d h.2).trans eq⟩

end

/-- No meeting or covering hypothesis. The bound κ can exceed ν⁺. -/
theorem stationary_countable_colors_of_bound (hn : ℵ₀ ≤ ν) (le : Order.succ ν ≤ κ)
    (bound : Cardinal.lift.{u} (min dominatingNumber (uniformity Cichon.category)) ≤ κ)
    (I : Type u) [Nonempty I] [Countable I] :
    ∃ C : Set (Point (Order.succ ν) → I), #C ≤ κ ∧
      ∀ S : Set (Point (Order.succ ν)), Stationary S →
        ∃ c ∈ C, ∀ i, Stationary {x ∈ S | c x = i} := by
  obtain ⟨D,ds,works⟩ := countable_palette_of_bound bound
  have size : #(Point (Order.succ ν)) = Order.succ ν := mk_ord_toType _
  have inf := hn.trans (Order.lt_succ ν).le
  obtain ⟨F,num,good⟩ := countable_palette_transfer (inf.trans le) (size.trans_le le) ds works
  obtain ⟨read,surj⟩ := exists_surjective_nat I
  let P := (fun f => read ∘ f) '' F
  have small : #P ≤ κ := mk_image_le.trans num
  refine stationary_palette_of_bound hn (Ordinal.type_toType _)
    ((Order.lt_succ ν).le.trans le) small ?_
  intro s hs
  obtain ⟨c,hc,all⟩ := good s (aleph0_le_mk_set.mp (inf.trans_eq (hs.trans size).symm))
  refine ⟨read ∘ c,mem_image_of_mem (fun f => read ∘ f) hc,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := surj i
  obtain ⟨x,hx,eq⟩ := (all j).nonempty
  exact ⟨x,hx,congrArg read eq⟩

theorem stationary_regular_colors_of_bound (hn : ℵ₀ ≤ ν) (le : Order.succ ν ≤ κ)
    (reg : (#I).IsRegular) (hi : #I ≤ Order.succ ν) (bound : 2 ^ #I ≤ κ) :
    ∃ C : Set (Point (Order.succ ν) → I), #C ≤ κ ∧
      ∀ S : Set (Point (Order.succ ν)), Stationary S →
        ∃ c ∈ C, ∀ i, Stationary {x ∈ S | c x = i} := by
  have size : #(Point (Order.succ ν)) = Order.succ ν := mk_ord_toType _
  have low := (Order.lt_succ ν).le.trans le
  obtain ⟨F,num,good⟩ := regular_palette_transfer reg (hn.trans low) (size.trans_le le) bound
  exact stationary_palette_of_bound hn (Ordinal.type_toType _) low num
    (fun s hs => good s (hi.trans_eq (hs.trans size).symm))

end InfinitaryCombinatorics
