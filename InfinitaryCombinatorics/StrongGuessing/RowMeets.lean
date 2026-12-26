import InfinitaryCombinatorics.StrongGuessing.Exclusions
import InfinitaryCombinatorics.Principles.SquareReflection
import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial
import InfinitaryCombinatorics.Principles.ClubGuessing

/-! # Intersection and proper initial segments of long rows

At a point of uncountable cofinality the intersection of the
square club with a club accumulating there is cofinal. There
are proper accumulation points arbitrarily far along this
intersection.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


omit [WellFoundedLT X] in
theorem acc_strict (h : z ∈ StrictLimitPoints s) :
    IsCofinal {y : Iio z | y.val ∈ s} := by
  intro x
  obtain ⟨y,m,l,k⟩ := h.2 x.val x.property
  exact ⟨⟨y,k⟩,m,l.le⟩

omit [WellFoundedLT X] in
theorem Limit.noMax (h : Limit z) : NoMaxOrder (Iio z) := by
  constructor
  intro x
  obtain ⟨y,_,l,k⟩ := h.2 x.val x.property
  exact ⟨⟨y,k⟩,l⟩

theorem acc_inter {E : Set X} (r : ClubBelow s z) (unc : ℵ₀ < Order.cof (Iio z))
    (a : z ∈ StrictLimitPoints E) (d : IsClub E) : z ∈ StrictLimitPoints (s ∩ E) := by
  have l : Limit z := strictLimitPoints_mono (subset_univ _) a
  let _inst := Limit.noMax l
  let _ne : Nonempty (Iio z) := ⟨⟨l.1.choose,l.1.choose_spec⟩⟩
  have both := IsClub.inter unc.ne'
    (strictLimitPoints_isClub unc.ne' (acc_strict r.2.1))
    (strictLimitPoints_isClub unc.ne' (acc_strict a))
  refine ⟨a.1,?_⟩
  intro x h
  obtain ⟨t,k⟩ := exists_gt (⟨x,h⟩ : Iio z)
  obtain ⟨y,⟨m,n⟩,u⟩ := both.isCofinal t
  exact ⟨y.val,⟨r.2.2 _ y.property (acc_below m),
    strictLimitPoints_subset_of_dirSupClosed d.dirSupClosed (acc_below n)⟩,
    k.trans_le u,y.property⟩

theorem acc_above (unc : ℵ₀ < Order.cof (Iio z)) (a : z ∈ StrictLimitPoints s)
    (h : x < z) : ∃ y < z, x < y ∧ y ∈ StrictLimitPoints s := by
  have l : Limit z := strictLimitPoints_mono (subset_univ _) a
  let _inst := Limit.noMax l
  let _ne : Nonempty (Iio z) := ⟨⟨l.1.choose,l.1.choose_spec⟩⟩
  obtain ⟨t,k⟩ := exists_gt (⟨x,h⟩ : Iio z)
  obtain ⟨y,m,u⟩ := (strictLimitPoints_isClub unc.ne' (acc_strict a)).isCofinal t
  exact ⟨y.val,y.property,k.trans_le u,acc_below m⟩

theorem SquareRows.small_of_cof (c : SquareRows κ C) (l : Limit z)
    (big : κ.ord.cof < Order.cof (Iio z)) : #(C z) < κ := by
  have r := c.clubs.1 z l
  suffices typeLT (C z) < κ.ord from lt_ord.mp this
  apply (c.short z l).lt_of_ne
  intro e
  exact big.ne' ((ShelahGuessing.cof_of_trace r.1 r.2.1).trans
    ((cof_type (C z)).symm.trans (congrArg Ordinal.cof e)))

theorem height_nonempty (hk : ℵ₀ ≤ κ) : Nonempty (Height κ) :=
  PCF.point_nonempty (isRegular_succ hk)

theorem index_nonempty (hk : ℵ₀ ≤ κ) : Nonempty (Index κ) :=
  mk_ne_zero_iff.mp ((aleph0_pos.trans_le hk).trans_eq (index_card κ).symm).ne'

theorem index_lt (i : Index κ) : typein LT.lt i < κ.ord :=
  (typein_lt_type _ _).trans_eq (type_toType _)

theorem index_of_lt {θ : Ordinal.{u}} (h : θ < κ.ord) :
    ∃ i : Index κ, typein LT.lt i = θ := typein_surj _ (h.trans_eq (type_toType _).symm)


end InfinitaryCombinatorics.StrongGuessing
