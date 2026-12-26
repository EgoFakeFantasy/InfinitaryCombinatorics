import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalDefs

/-! # Selecting ranks in a club and its initial segments

The parameter τ always represents the order type of the entire club.
Every proper trace is tested against the *same* cofinal set in τ.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
  [LinearOrder Y] [WellFoundedLT Y]
  {τ : Y} {d : Set (Iio τ)} {C : Set X} {γ β x : X}

/-- Choose exactly those members whose rank occurs in d. -/
def selected (C : Set X) {τ : Y} (d : Set (Iio τ)) : Set X :=
  {x | ∃ hx : x ∈ C, ∃ y : d, typein LT.lt (⟨x,hx⟩ : C) = typein LT.lt y.val.val}

theorem selected_subset : selected C d ⊆ C := by
  rintro x ⟨hx,_⟩
  exact hx

theorem type_section (h : x ∈ C) :
    typeLT (C ∩ Iio x : Set X) = typein LT.lt (⟨x,h⟩ : C) := by
  rw [← type_Iio_lt]
  exact Ordinal.type_eq.mpr ⟨⟨Equiv.Set.sep C (· < x),Iff.rfl⟩⟩

theorem selected_section (C : Set X) (d : Set (Iio τ)) (β : X) :
    selected (C ∩ Iio β) d = selected C d ∩ Iio β := by
  have eq (x : X) (hx : x ∈ C ∩ Iio β) :
      typein LT.lt (⟨x,hx⟩ : ↥(C ∩ Iio β)) = typein LT.lt (⟨x,hx.1⟩ : C) := by
    rw [← type_section hx,← type_section hx.1,inter_assoc,
      inter_eq_self_of_subset_right (Iio_subset_Iio (mem_Iio.mp hx.2).le)]
  ext x
  constructor
  · rintro ⟨hx,y,hy⟩
    exact ⟨⟨hx.1,y,(eq x hx).symm.trans hy⟩,hx.2⟩
  · rintro ⟨⟨hx,y,hy⟩,hb⟩
    exact ⟨⟨hx,hb⟩,y,(eq x ⟨hx,hb⟩).trans hy⟩

omit [WellFoundedLT X] in
private theorem rank_above (hd : IsCofinal d) {α : Ordinal.{u}}
    (h : α < typein LT.lt τ) : ∃ y : d, α ≤ typein LT.lt y.val.val := by
  obtain ⟨z,hz⟩ := typein_surj _ (h.trans (typein_lt_type LT.lt τ))
  have hzτ := (typein_lt_typein LT.lt).mp (hz.trans_lt h)
  obtain ⟨y,hy,hzy⟩ := hd ⟨z,hzτ⟩
  exact ⟨⟨y,hy⟩,hz.ge.trans ((typein_le_typein _).mpr (not_lt.mpr hzy))⟩

theorem selected_cofinal (hc : CofinalIn C γ) (hd : IsCofinal d)
    (he : typeLT C = typein LT.lt τ) : CofinalIn (selected C d) γ := by
  refine ⟨selected_subset.trans hc.1,hc.2.1,fun x hx => ?_⟩
  obtain ⟨z,hz,hxz,_⟩ := hc.2.2 x hx
  let a : C := ⟨z,hz⟩
  obtain ⟨y,hy⟩ := rank_above hd ((typein_lt_type LT.lt a).trans_eq he)
  obtain ⟨b,hb⟩ := typein_surj _
    (((typein_lt_typein LT.lt).mpr (mem_Iio.mp y.val.property)).trans_eq he.symm)
  have hab : a ≤ b := not_lt.mp ((typein_le_typein _).mp (hy.trans_eq hb.symm))
  exact ⟨b.val,⟨b.property,y,hb⟩,hxz.trans_le hab,hc.1 b.property⟩

/-- Below a proper cut, the selected points inject into a proper initial
segment of the ω₁-sequence. -/
theorem selected_countable (hd : IsCofinal d)
    (ho : typeLT d = (ℵ₁ : Cardinal.{u}).ord) (hlt : typeLT C < typein LT.lt τ) :
    #(selected C d) ≤ ℵ₀ := by
  obtain ⟨p,hp⟩ := rank_above hd hlt
  let a (x : selected C d) : C := ⟨x.val,selected_subset x.property⟩
  have point (x : selected C d) :
      ∃ y : Iio p, typein LT.lt (a x) = typein LT.lt y.val.val.val := by
    obtain ⟨hx,y,hy⟩ := x.property
    have hy' : typein LT.lt (a x) = typein LT.lt y.val.val := hy
    have hlow := hy'.symm.trans_lt ((typein_lt_type LT.lt (a x)).trans_le hp)
    exact ⟨⟨y,(typein_lt_typein (α := Y) LT.lt).mp hlow⟩,hy⟩
  choose f hf using point
  have hinj : Function.Injective f := by
    intro x z hxz
    have ht : typein LT.lt (a x) = typein LT.lt (a z) := by rw [hf,hf,hxz]
    exact Subtype.ext (congrArg (fun i : C => i.val) ((typein_injective LT.lt) ht))
  have hb : #(Iio p) < ℵ₁ := lt_ord.mp ((typein_lt_type LT.lt p).trans_eq ho)
  exact lt_aleph_one_iff.mp ((mk_le_of_injective hinj).trans_lt hb)

end InfinitaryCombinatorics.ShelahGuessing
