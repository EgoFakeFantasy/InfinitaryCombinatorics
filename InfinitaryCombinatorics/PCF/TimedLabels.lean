import InfinitaryCombinatorics.PCF.MeetingThrough
import InfinitaryCombinatorics.Principles.ShelahGuessing.FunctionHits

/-!
# Finite labels in a descent through sets

A low cofinality step costs one label below σ. At a high cofinality step
a product coordinate chooses the child, independently of the label.
A finite record includes the initial position as well as the low choices.
-/

namespace InfinitaryCombinatorics.PCF.Timed
open Set Cardinal
universe u

variable {σ : Cardinal.{u}} {X : Type u}

/-- A single countable set of labels contains the complete records
of infinitely many rows. The row records are allowed to repeat. -/
theorem label_tables (hs : ℵ₁ ≤ σ) (meet : ShelahGuessing.H ℵ₁ σ) :
    ∃ T : Set (Set (Point σ)), #T ≤ σ ∧ (∀ t ∈ T, #t ≤ ℵ₀) ∧
      ∀ (Y : Type u) (l : Y → Finset (Point σ)) (S : Set Y), ¬ S.Countable →
        ∃ t : T, ∃ v ⊆ S, v.Countable ∧ v.Infinite ∧
          ∀ i ∈ v, (l i : Set (Point σ)) ⊆ t.val := by
  have hi := aleph0_lt_aleph_one.le.trans hs
  let : Infinite (Point σ) := aleph0_le_mk_iff.mp (hi.trans_eq (mk_ord_toType _).symm)
  obtain ⟨e⟩ : Nonempty (Finset (Point σ) ↪ Point σ) := (mk_finset_of_infinite _).le
  obtain ⟨D,num,count,hit⟩ := meet.hit_functions hi
  let tags (d : D) := ⋃ v : e ⁻¹' d.val, (v.val : Set (Point σ))
  have small (d : D) : #(tags d) ≤ ℵ₀ :=
    union_size le_rfl ((mk_preimage_of_injective e d.val e.injective).trans (count _ d.property))
      (fun v => (mk_finset_lt_aleph0 v.val).le)
  refine ⟨range tags,mk_range_le.trans num,forall_mem_range.mpr small,?_⟩
  intro Y l S many
  have large : ℵ₁ ≤ #S :=
    le_of_not_gt fun lt => many (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp lt))
  let f (i : S) := e (l i.val)
  obtain ⟨d,hd,wide⟩ := hit S f large
  obtain ⟨v,sub,cnt,inf⟩ := (aleph0_le_mk_set.mp wide).exists_subset_countable_infinite
  let t : D := ⟨d,hd⟩
  refine ⟨⟨tags t,mem_range_self t⟩,Subtype.val '' v,Subtype.coe_image_subset S v,
    cnt.image _,inf.image Subtype.val_injective.injOn,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact subset_iUnion (fun w : e ⁻¹' t.val => (w.val : Set (Point σ))) ⟨l i.val,sub hi⟩

private theorem split_cell (hs : ℵ₁ ≤ σ) (Z : Set X) :
    ∃ ρ : Cardinal.{u}, ρ.IsRegular ∧ σ < ρ ∧ ρ ≤ max (Order.succ σ) #Z ∧
      ∃ f : Point ρ → Point σ → Set X,
        (∀ j k, f j k ⊆ Z ∧ (ℵ₁ < #Z → #(f j k) < #Z)) ∧
        ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ k, x ∈ f j k := by
  have hi := aleph0_lt_aleph_one.le.trans hs
  have reg := isRegular_succ hi
  obtain ⟨p⟩ := point_nonempty reg
  obtain ⟨k₀⟩ : Nonempty (Point σ) :=
    Ordinal.nonempty_toType_iff.mpr (ord_pos.mpr (aleph0_pos.trans_le hi)).ne'
  rcases le_or_gt #Z ℵ₁ with small | wide
  · exact ⟨_,reg,Order.lt_succ _,le_max_left _ _,fun _ _ => Z,
      fun _ _ => ⟨Subset.rfl,fun h => (h.not_ge small).elim⟩,
      fun _ hx => ⟨p,fun _ _ => ⟨k₀,hx⟩⟩⟩
  let ρ := (#Z).ord.cof
  have inf := (aleph0_lt_aleph_one.trans wide).le
  have regular : ρ.IsRegular := isRegular_cof (isSuccLimit_ord inf)
  obtain ⟨P,thin,cover⟩ := cell_filtration Z inf ρ rfl
  let Q (i : Point ρ) := P i ∩ Z
  have shrink (i) : Q i ⊆ Z ∧ (ℵ₁ < #Z → #(Q i) < #Z) :=
    ⟨inter_subset_right,fun _ => (mk_le_mk_of_subset inter_subset_left).trans_lt (thin i)⟩
  rcases le_or_gt ρ σ with low | high
  · obtain ⟨e⟩ : Nonempty (Point ρ ↪ Point σ) :=
      (mk_ord_toType _).trans_le (low.trans_eq (mk_ord_toType _).symm)
    let := point_nonempty regular
    obtain ⟨g,left⟩ := e.injective.hasLeftInverse
    refine ⟨_,reg,Order.lt_succ _,le_max_left _ _,fun _ k => Q (g k),
      fun _ _ => shrink _,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    refine ⟨p,fun _ _ => ⟨e i,?_⟩⟩
    change x ∈ Q (g (e i))
    rw [left i]
    exact ⟨hi i le_rfl,hx⟩
  refine ⟨ρ,regular,high,(Ordinal.cof_ord_le _).trans (le_max_right _ _),
    fun j _ => Q j,fun _ _ => shrink _,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := cover x hx
  exact ⟨i,fun j hj => ⟨k₀,hi j hj,hx⟩⟩

/-- The factor bound is local to the current cell. A single bound on
the initial cells therefore suffices for the entire descent. -/
theorem labelled_descent (hs : ℵ₁ ≤ σ) :
    ∃ a : Set X → Cardinal.{u}, (∀ Z, (a Z).IsRegular) ∧ (∀ Z, σ < a Z) ∧
      (∀ Z, a Z ≤ max (Order.succ σ) #Z) ∧
      ∃ f : ∀ Z : Set X, Point (a Z) → Point σ → Set X,
        (∀ Z j k, f Z j k ⊆ Z ∧ (ℵ₁ < #Z → #(f Z j k) < #Z)) ∧
        ∀ Z, ∀ x ∈ Z, ∃ i, ∀ j ≥ i, ∃ k, x ∈ f Z j k := by
  choose a hr big bound data using split_cell (X := X) hs
  choose f shrink cover using data
  exact ⟨a,hr,big,bound,f,shrink,cover⟩

end InfinitaryCombinatorics.PCF.Timed
