import InfinitaryCombinatorics.Principles.ShelahGuessing.Initial

/-! # A club of multiples below any larger cardinal

Closedness uses the largest multiple of the final cardinality below
the proposed supremum. The club may start at any infinite base θ.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {θ μ : Cardinal.{u}}

def multiples (θ μ : Cardinal.{u}) : Set (Point μ) :=
  {x | θ ≤ #(Iio x) ∧ ∃ ξ : Ordinal.{u}, typein LT.lt x = (#(Iio x)).ord * ξ}

private theorem multiples_cofinal (ht : ℵ₀ ≤ θ) (hm : θ < μ) :
    IsCofinal (multiples θ μ) := by
  intro x
  let ρ := max θ #(Iio x)
  let α := typein LT.lt x
  have hr : ℵ₀ ≤ ρ := ht.trans (le_max_left _ _)
  have hrm : ρ < μ := max_lt hm (size_below x)
  have hp := ord_pos.mpr (aleph0_pos.trans_le hr)
  have hb : α.card + 1 ≤ ρ :=
    (add_le_add (show α.card ≤ ρ from le_max_right _ _) le_rfl).trans_eq (add_one_eq hr)
  have he : (ρ.ord * (α + 1)).card = ρ := by
    rw [card_mul,card_ord,card_add_one,Cardinal.mul_eq_left hr hb (by simp)]
  have hlo : α < ρ.ord * (α + 1) :=
    (show α < α + 1 from lt_add_one _).trans_le (Ordinal.le_mul_right _ hp)
  have hhi : ρ.ord * (α + 1) < typeLT (Point μ) :=
    (lt_ord.mpr (he.trans_lt hrm)).trans_eq (type_toType _).symm
  obtain ⟨y,hy⟩ := typein_surj _ hhi
  have hyc : #(Iio y) = ρ := (congrArg Ordinal.card hy).trans he
  exact ⟨y,⟨(le_max_left _ _).trans_eq hyc.symm,α + 1,by rw [hyc]; exact hy⟩,
    ((typein_lt_typein _).mp (hlo.trans_eq hy.symm)).le⟩

private theorem multiples_closed (ht : ℵ₀ ≤ θ) : DirSupClosed (multiples θ μ) := by
  intro d hd hn _ z hz
  obtain ⟨a,ha⟩ := hn
  let ρ := #(Iio z)
  let δ := typein LT.lt z
  have hr : θ ≤ ρ :=
    (hd ha).1.trans (mk_le_mk_of_subset (Iio_subset_Iio (hz.1 ha)))
  have hp := (ord_pos.mpr (aleph0_pos.trans_le (ht.trans hr))).ne'
  let b := ρ.ord * (δ / ρ.ord)
  have hb : b ≤ δ := Ordinal.mul_div_le _ _
  have hlo : ρ.ord ≤ b :=
    Ordinal.le_mul_left _ ((Ordinal.div_pos hp).mpr (ord_card_le δ))
  refine ⟨hr,δ / ρ.ord,le_antisymm ?_ hb⟩
  obtain ⟨y,hy⟩ := typein_surj _ (hb.trans_lt (typein_lt_type LT.lt z))
  have hu : y ∈ upperBounds d := by
    intro x hx
    by_contra! hyx
    have hxl : b < typein LT.lt x := hy.symm.trans_lt ((typein_lt_typein _).mpr hyx)
    have hxz := hz.1 hx
    have hxρ : #(Iio x) = ρ := le_antisymm
      (mk_le_mk_of_subset (Iio_subset_Iio hxz)) (ord_le.mp (hlo.trans hxl.le))
    obtain ⟨ξ,hξ⟩ := (hd hx).2
    rw [hxρ] at hξ
    have hδ : typein LT.lt x ≤ δ := (typein_le_typein _).mpr (not_lt.mpr hxz)
    have hξ' := (Ordinal.mul_le_iff_le_div hp).mp (hξ.ge.trans hδ)
    exact hxl.not_ge (hξ.trans_le (mul_le_mul_right hξ' ρ.ord))
  exact ((typein_le_typein _).mpr (not_lt.mpr (hz.2 hu))).trans_eq hy

theorem multiples_club (ht : ℵ₀ ≤ θ) (hm : θ < μ) :
    IsClub (multiples θ μ) :=
  ⟨multiples_closed ht,multiples_cofinal ht hm⟩

end InfinitaryCombinatorics.ShelahGuessing
