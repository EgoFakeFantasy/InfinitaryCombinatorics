import InfinitaryCombinatorics.PCF.ChartLimitClosure
import InfinitaryCombinatorics.Principles.ShelahGuessing.Sections

/-! # One family of lists for every smaller infinite cofinality

The two keys for a row are the cut in the original chart and the order
type *before* taking a trace. Unlike a weak square, only these particular
club witnesses must have all their proper accumulation traces on the lists.
-/

namespace InfinitaryCombinatorics.ShelahGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X Y : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
  {χ : Cardinal.{u}}

/-- Selection of ranks cannot increase the order type of the index set. -/
theorem selected_type_le (C : Set X) {τ : Y} (d : Set (Iio τ)) :
    typeLT (selected C d) ≤ typeLT d := by
  let a (x : selected C d) : C := ⟨x.val,selected_subset x.property⟩
  have hit (x : selected C d) : ∃ y : d, typein LT.lt (a x) = typein LT.lt y.val.val := by
    obtain ⟨_,y,hy⟩ := x.property
    exact ⟨y,hy⟩
  choose f hf using hit
  have h : StrictMono f := by
    intro x y lt
    have e := (typein_lt_typein LT.lt).mpr (show a x < a y from lt)
    rw [hf,hf] at e
    exact (typein_lt_typein (α := Y) LT.lt).mp e
  exact type_le_iff'.mpr ⟨⟨⟨f,h.injective⟩,fun {_ _} => h.lt_iff_lt⟩⟩

/-- A single list system at χ⁺, with no width cost for varying the
cofinality of the target. -/
def ShortClubLists (χ : Cardinal.{u}) : Prop :=
  ∃ F : Level χ → Set (Set (Level χ)),
    (∀ x, #(F x) ≤ χ ∧ ∀ A ∈ F x, ClubBelow A x ∧ typeLT A < χ.ord) ∧
    ∀ z : Level χ, (Order.cof (Iio z)).IsRegular → Order.cof (Iio z) < χ →
      ∃ R, ClubBelow R z ∧ typeLT R = (Order.cof (Iio z)).ord ∧
        ∀ x < z, x ∈ StrictLimitPoints R → R ∩ Iio x ∈ F x

theorem ShortClubLists.of_regular (hr : χ.IsRegular) : ShortClubLists χ := by
  obtain ⟨e,he⟩ := PCF.initial_charts (X := Level χ) hr
    (fun z => Order.lt_succ_iff.mp (size_below z))
  choose d hd ho using fun τ : Point χ => exists_ord_cof_eq (Iio τ)
  let B := PCF.chartSegment e
  let row (x : Level χ) (p : Point χ × Point χ) :=
    PCF.closeRow (selected (B x p.1) (d p.2)) x
  let F (x : Level χ) := {A ∈ range (row x) | ClubBelow A x ∧ typeLT A < χ.ord}
  refine ⟨F,fun x => ⟨?_,fun _ h => h.2⟩,fun z hz hcf => ?_⟩
  · refine (mk_le_mk_of_subset (show F x ⊆ range (row x) from fun _ h => h.1)).trans
      (mk_range_le.trans ?_)
    rw [mk_prod,Point,mk_ord_toType,Cardinal.lift_id,mul_eq_self hr.aleph0_le]
  obtain ⟨U,hU,hu⟩ := Order.exists_cof_eq (Iio z)
  have hs : Subtype.val '' U ⊆ Iio z := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨i,_,keep,coh,closed⟩ := PCF.chartSegment_with_limits hr hz hcf he hs
    (mk_image_le.trans_lt (hu.trans_lt hcf))
  have lim := limit_of_cof hz.aleph0_le
  have hc : CofinalIn (B z i) z := by
    refine ⟨fun _ h => h.1,lim.1,fun x hx => ?_⟩
    obtain ⟨y,_,hxy,hy⟩ := lim.2 _ hx
    obtain ⟨a,ha,hya⟩ := hU ⟨y,hy⟩
    exact ⟨a.val,keep (mem_image_of_mem _ ha),hxy.trans_le hya,a.property⟩
  have ht : typeLT (B z i) < typeLT (Point χ) :=
    (lt_ord.mpr (PCF.chartSegment_small he z i)).trans_eq (type_toType _).symm
  obtain ⟨τ,hτ⟩ := typein_surj _ ht
  have hτc : Order.cof (Iio τ) = Order.cof (Iio z) := by
    rw [Order.cof_Iio,hτ,cof_type,← cof_of_trace hc.1 hc.2]
  let A := selected (B z i) (d τ)
  have ha := selected_cofinal hc (hd τ) hτ.symm
  have hm : typeLT A = (Order.cof (Iio z)).ord :=
    le_antisymm ((selected_type_le _ _).trans_eq ((ho τ).trans
      (congrArg Cardinal.ord hτc))) (PCF.row_type_lower ha.1 ha.2)
  have hclub : ClubBelow (PCF.closeRow A z) z :=
    ⟨inter_subset_right,strictLimitPoints_mono (show A ⊆ PCF.closeRow A z from fun _ h => ⟨Or.inl h,ha.1 h⟩) ha.2,
      fun _ lt h => ⟨Or.inr (PCF.closeRow_limit h),lt⟩⟩
  have htype := PCF.closeRow_type ha.1 ha.2 hm
  refine ⟨_,hclub,htype,fun x hx hlim => ?_⟩
  have hax : x ∈ StrictLimitPoints A := PCF.closeRow_limit hlim
  have hax' : x ∈ StrictLimitPoints (A ∩ Iio x) := by
    refine ⟨hax.1,fun t ht => ?_⟩
    obtain ⟨y,hy,ty,yx⟩ := hax.2 _ ht
    exact ⟨y,⟨hy,yx⟩,ty,yx⟩
  have hsmall := PCF.short_cut ha.2 hm.le hx
  have hmem := closed (A ∩ Iio x) (inter_subset_left.trans selected_subset) hsmall
    (show x ∈ StrictLimitPoints (A ∩ Iio x) ∩ Iio z from ⟨hax',hx⟩)
  refine ⟨⟨(i,τ),?_⟩,hclub.trace hx.le hlim,?_⟩
  · change PCF.closeRow (selected (B x i) (d τ)) x = _
    rw [show B x i = B z i ∩ Iio x from coh x hmem,selected_section,PCF.closeRow_cut _ hx]
  · rw [type_section (hclub.2.2 x hx hlim)]
    exact (typein_lt_type _ _).trans_le (htype.trans_le (ord_le_ord.mpr hcf.le))

theorem ShortClubLists.at_aleph_one (h : ShortClubLists χ) (hu : ℵ₁ < χ) :
    CoherentLists χ := by
  obtain ⟨F,hF,hz⟩ := h
  refine ⟨F,fun x _ => ⟨(hF x).1,fun A ha =>
    ⟨((hF x).2 A ha).1,((hF x).2 A ha).2.le⟩⟩,fun z he => ?_⟩
  obtain ⟨A,club,t,cut⟩ := hz z (he.symm ▸ isRegular_aleph_one) (he.trans_lt hu)
  exact ⟨A,club,t.trans_le (ord_le_ord.mpr (he.trans_lt hu).le),cut⟩

theorem CoherentLists.of_regular (hr : χ.IsRegular) (hu : ℵ₁ < χ) : CoherentLists χ :=
  (ShortClubLists.of_regular hr).at_aleph_one hu

end InfinitaryCombinatorics.ShelahGuessing
