import InfinitaryCombinatorics.Principles.ShelahGuessing.Defs
import InfinitaryCombinatorics.Principles.SquareReflection

/-! # Proper initial segments of a test set and their bounds -/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u
variable {κ θ μ : Cardinal.{u}} {X : Type u} [LinearOrder X] [WellFoundedLT X]
  {w E : Set X} {γ j : X}

theorem size_below (x : Point μ) : #(Iio x) < μ :=
  lt_ord.mp ((typein_lt_type LT.lt x).trans_eq (type_toType _))

omit [WellFoundedLT X] in
theorem size_to (x : X) (h : ℵ₀ ≤ #(Iio x)) : #(Iic x) = #(Iio x) := by
  rw [← insert_Iio, mk_insert self_notMem_Iio, add_one_eq h]

theorem size_of_type (hw : typeLT w = κ.ord) : #w = κ :=
  (congrArg Ordinal.card hw).trans (card_ord _)

/-- The first θ members are bounded by a specific member of w. This
works even when θ is larger than the cofinality of the test set. -/
theorem first_segment (h : θ < #w) :
    ∃ x ∈ w, #(w ∩ Iio x : Set X) = θ := by
  have ho := (ord_lt_ord.mpr h).trans_le (ord_le_type (α := w) LT.lt)
  obtain ⟨x,hx⟩ := typein_surj _ ho
  exact ⟨x.val,x.property,(mk_sep w (· < x.val)).trans
    ((congrArg Ordinal.card hx).trans (card_ord _))⟩

omit [WellFoundedLT X] in
theorem above_of_lub (hw : IsLUB w γ) (hj : j < γ) : ∃ x ∈ w, j < x := by
  by_contra hn
  exact hj.not_ge (hw.2 fun x hx => le_of_not_gt fun h => hn ⟨x,hx,h⟩)

theorem size_cut (hw : typeLT w = κ.ord) (hs : IsLUB w γ) (hj : j < γ) :
    #(w ∩ Iio j : Set X) < κ := by
  obtain ⟨x,hx,hjx⟩ := above_of_lub hs hj
  let y : w := ⟨x,hx⟩
  exact (mk_le_mk_of_subset (inter_subset_inter_right w (Iio_subset_Iio hjx.le))).trans_lt
    ((mk_sep w (· < x)).trans_lt (lt_ord.mp ((typein_lt_type LT.lt y).trans_eq hw)))

omit [WellFoundedLT X] in
theorem cof_of_trace (hs : w ⊆ Iio γ) (ha : γ ∈ StrictLimitPoints w) :
    Order.cof (Iio γ) = Order.cof w := by
  let f : w → Iio γ := fun x => ⟨x.val,hs x.property⟩
  have hm : StrictMono f := fun _ _ h => h
  refine (Order.cof_congr_of_strictMono hm ?_).symm
  intro x
  obtain ⟨y, hy, hxy, _⟩ := ha.2 x.val x.property
  exact ⟨_,mem_range_self (f := f) (⟨y,hy⟩ : w),hxy.le⟩

/-- Cofinality is computed at the actual supremum, never at μ. -/
theorem test_limit (hw : typeLT w = κ.ord) (hc : ℵ₀ ≤ κ.ord.cof)
    (hs : IsLUB w γ) :
    w ⊆ Iio γ ∧ γ ∈ StrictLimitPoints w ∧ Order.cof (Iio γ) = κ.ord.cof := by
  have he : Order.cof w = κ.ord.cof := (cof_type w).symm.trans (congrArg Ordinal.cof hw)
  have hw' := hc.trans_eq he.symm
  let : NoMaxOrder w := (noTopOrder_iff_noMaxOrder _).mp
    (Order.cof_ne_one_iff.mp (one_lt_aleph0.trans_le hw').ne')
  have hb : w ⊆ Iio γ := by
    intro x hx
    obtain ⟨y,hy⟩ := exists_gt (⟨x,hx⟩ : w)
    exact (show x < y.val from hy).trans_le (hs.1 y.property)
  obtain ⟨x⟩ := Order.cof_ne_zero_iff.mp (aleph0_pos.trans_le hw').ne'
  have ha : γ ∈ StrictLimitPoints w := by
    refine ⟨⟨x.val,hb x.property⟩, fun y hy => ?_⟩
    obtain ⟨z,hz,hyz⟩ := above_of_lub hs hy
    exact ⟨z,hz,hyz,hb hz⟩
  exact ⟨hb,ha,(cof_of_trace hb ha).trans he⟩

/-- Accumulation points of E are cofinal *below* any accumulation point
of uncountable cofinality. No regularity of the ground order is needed. -/
theorem acc_between (ha : γ ∈ StrictLimitPoints E) (hc : ℵ₀ < Order.cof (Iio γ))
    (hj : j < γ) : ∃ y ∈ StrictLimitPoints E, j < y ∧ y < γ := by
  let : Nonempty (Iio γ) := ⟨⟨j,hj⟩⟩
  let : NoMaxOrder (Iio γ) := (noTopOrder_iff_noMaxOrder _).mp
    (Order.cof_ne_one_iff.mp (one_lt_aleph0.trans hc).ne')
  have hco : IsCofinal {x : Iio γ | x.val ∈ E} := by
    intro x
    obtain ⟨y,hy,h1,h2⟩ := ha.2 x.val x.property
    exact ⟨⟨y,h2⟩,hy,h1.le⟩
  obtain ⟨b,hb⟩ := exists_gt (⟨j,hj⟩ : Iio γ)
  obtain ⟨y,hy,hby⟩ := strictLimitPoints_isCofinal hc.ne' hco b
  exact ⟨y.val,acc_below hy,hb.trans_le hby,y.property⟩

end InfinitaryCombinatorics.ShelahGuessing
