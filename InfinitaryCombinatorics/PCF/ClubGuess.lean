import InfinitaryCombinatorics.PCF.Progressive

/-! Club guessing by successive drops. The stationary version works over any
stationary set of the specified cofinality. The original size estimate
is its projection to unrestricted cofinality points. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {χ σ τ : Cardinal.{u}}

theorem point_nonempty (h : χ.IsRegular) : Nonempty (Point χ) :=
  mk_ne_zero_iff.mp (by rw [Point, mk_ord_toType]; exact (aleph0_pos.trans_le h.aleph0_le).ne')

theorem initial_small (x : Point χ) : #(Iio x) < χ :=
  lt_ord.mp (typein_lt_self x)

theorem sup_cofinality {X : Type u} [ConditionallyCompleteLinearOrder X]
    (hχ : χ.IsRegular) {g : Point χ → X} (hg : StrictMono g) (hb : BddAbove (range g)) :
    (∀ i, g i < sSup (range g)) ∧ Order.cof (Iio (sSup (range g))) = χ := by
  letI := Cardinal.noMaxOrder hχ.aleph0_le
  letI := point_nonempty hχ
  let δ := sSup (range g)
  have hlt (t) : g t < δ := by
    obtain ⟨u,hu⟩ := exists_gt t
    exact (hg hu).trans_le (le_csSup hb (mem_range_self u))
  let e : Point χ → Iio δ := fun t => ⟨g t,hlt t⟩
  have he : StrictMono e := fun _ _ h => hg h
  have heco : IsCofinal (range e) := by
    intro x
    obtain ⟨_,⟨t,rfl⟩,h⟩ := (lt_csSup_iff hb (range_nonempty g)).mp x.property
    exact ⟨e t,mem_range_self t,h.le⟩
  exact ⟨hlt, (Order.cof_congr_of_strictMono he heco).symm.trans
    ((cof_toType _).trans hχ.cof_ord)⟩

theorem club_cof_point (hχ : χ.IsRegular) (hτ : τ.IsRegular) (hl : χ < τ)
    {C : Set (Point τ)} (hc : IsClub C) :
    ∃ δ : Point τ, Order.cof (Iio δ) = χ ∧ δ ∈ StrictLimitPoints C := by
  classical
  letI := point_nonempty hχ
  letI := point_nonempty hτ
  letI := WellFoundedLT.toOrderBot (Point τ)
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot (Point τ)
  have step (i : Point χ) (v : ∀ j, j < i → Point τ) :
      ∃ x ∈ C, ∀ j h, v j h < x := by
    obtain ⟨z, hz⟩ := strict_bound hτ ((initial_small i).trans hl)
      (fun j : Iio i => v j.val j.property)
    obtain ⟨x, hx, he⟩ := hc.isCofinal z
    exact ⟨x, hx, fun j h => (hz ⟨j,h⟩).trans_le he⟩
  let g : Point χ → Point τ := wellFounded_lt.fix fun i v => (step i v).choose
  have spec (i) : g i ∈ C ∧ ∀ j < i, g j < g i := by
    have he : g i = (step i (fun j _ => g j)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step i (fun j _ => g j)).choose_spec
  obtain ⟨b,hb⟩ := strict_bound hτ ((mk_ord_toType _).trans_lt hl) g
  have hbd : BddAbove (range g) := ⟨b, forall_mem_range.mpr fun i => (hb i).le⟩
  obtain ⟨hlt, he⟩ := sup_cofinality hχ (g := g) (fun _ j h => (spec j).2 _ h) hbd
  obtain ⟨i⟩ := point_nonempty hχ
  refine ⟨_, he, ⟨_,hlt i⟩, fun x hx => ?_⟩
  obtain ⟨_,⟨t,rfl⟩,h⟩ := (lt_csSup_iff hbd (range_nonempty g)).mp hx
  exact ⟨g t,(spec t).1,h,hlt t⟩

theorem stationary_drop_guess (hσ : σ.IsRegular) (hτ : τ.IsRegular)
    (hcs : χ < σ) (hst : σ < τ) {S : Set (Point τ)} (hs : PcfProject.Stationary S)
    (hS : ∀ δ ∈ S, Order.cof (Iio δ) = χ) :
    ∃ H : Point τ → Set (Point τ), ∀ C, IsClub C →
      ∃ δ ∈ S, H δ ⊆ Iio δ ∧ δ ∈ StrictLimitPoints (H δ) ∧ H δ ⊆ C := by
  classical
  let X := Point τ
  let Y := Point σ
  letI := point_nonempty hσ
  letI := point_nonempty hτ
  letI := WellFoundedLT.toOrderBot X
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  have hcf : Order.cof X = τ := (cof_toType _).trans hτ.cof_ord
  have hn := (hσ.aleph0_le.trans_lt (hst.trans_eq hcf.symm)).ne'
  choose A hA ha using fun δ : X => Order.exists_cof_eq (Iio δ)
  let cut (C : Set X) (t : X) := C ∩ Iic t
  let drop (C : Set X) (t : X) := sSup (cut C t)
  let H (C : Set X) (δ : X) : Set X :=
    {z | ∃ t : A δ, drop C t.val.val = z ∧ (∃ y ∈ C, y < drop C t.val.val)}
  by_contra! bad
  have avoid (C : Set X) : ∃ E : Set X, IsClub E ∧
      ∀ δ ∈ S, H C δ ⊆ Iio δ → δ ∈ StrictLimitPoints (H C δ) → ¬ H C δ ⊆ E := bad (H C)
  choose E he fail using avoid
  let prev (i : Y) (v : ∀ j, j < i → Set X) := ⋂ j : Iio i, v j.val j.property
  let D : Y → Set X := wellFounded_lt.fix fun i v => E (prev i v)
  let C (i : Y) := ⋂ j : Iio i, D j.val
  have eq (i) : D i = E (C i) := WellFounded.fix_eq _ _ i
  have hd (i) : IsClub (D i) := by rw [eq i]; exact he (C i)
  have hc (i) : IsClub (C i) := IsClub.iInter hn
    (lift_lt.mpr ((initial_small i).trans (hst.trans_eq hcf.symm))) (fun j => hd j.val)
  have hall : IsClub (⋂ i, D i) := IsClub.iInter hn
    (lift_lt.mpr ((mk_ord_toType _).trans_lt (hst.trans_eq hcf.symm))) hd
  letI := Cardinal.noMaxOrder hτ.aleph0_le
  obtain ⟨δ, hmδ, hlim⟩ := hs _ (strictLimitPoints_isClub hn hall.isCofinal)
  have hδ := hS δ hmδ
  -- Choose a common stage after all drops on this ladder have stabilized.
  have least (t : A δ) : ∃ i : Y, ∀ j, drop (C i) t.val.val ≤ drop (C j) t.val.val := by
    let f (i : Y) := drop (C i) t.val.val
    obtain ⟨_, ⟨i,rfl⟩, hm⟩ := wellFounded_lt.has_min (range f) (range_nonempty f)
    exact ⟨i, fun j => le_of_not_gt (hm _ (mem_range_self j))⟩
  choose p hp using least
  obtain ⟨i, hi⟩ := strict_bound hσ (((ha δ).trans hδ).trans_lt hcs) p
  have hbd (B : Set X) (t : X) : BddAbove (cut B t) := ⟨t, fun _ h => h.2⟩
  apply fail (C i) δ hmδ
  · rintro z ⟨t,rfl,y,_,hy⟩
    have ht : (cut (C i) t.val.val).Nonempty := by
      by_contra h
      simp [drop, not_nonempty_iff_eq_empty.mp h] at hy
    exact (csSup_le ht (fun _ h => h.2)).trans_lt t.val.property
  · refine ⟨hlim.1,fun x hx => ?_⟩
    obtain ⟨w, hw, hxw, hwδ⟩ := hlim.2 x hx
    obtain ⟨y, hy, hwy, hyδ⟩ := hlim.2 w hwδ
    obtain ⟨t,ht, hyt⟩ := hA δ ⟨y,hyδ⟩
    have hm : y ∈ cut (C i) t.val :=
      ⟨mem_iInter.mpr fun j => mem_iInter.mp hy j.val, hyt⟩
    have hl := hwy.trans_le (le_csSup (hbd _ _) hm)
    exact ⟨_,⟨⟨t,ht⟩, rfl, w, mem_iInter.mpr fun k => mem_iInter.mp hw k.val,hl⟩,
      hxw.trans hl,(csSup_le ⟨_,hm⟩ (fun _ h => h.2)).trans_lt t.property⟩
  rw [← eq i]
  rintro _ ⟨t, rfl, w, _, hw⟩
  have ht : (cut (C i) t.val.val).Nonempty := by
    by_contra h
    simp [drop, not_nonempty_iff_eq_empty.mp h] at hw
  letI := Cardinal.noMaxOrder hσ.aleph0_le
  obtain ⟨j, hij⟩ := exists_gt i
  have low : C i ⊆ C (p t) := fun _ h => mem_iInter.mpr fun k =>
    mem_iInter.mp h ⟨k.val,k.property.trans (hi t)⟩
  have upper : drop (C i) t.val.val ≤ drop (C (p t)) t.val.val :=
    csSup_le ht fun x hx => le_csSup (hbd _ _) ⟨low hx.1, hx.2⟩
  have hle := upper.trans (hp t j)
  by_cases hj : (cut (C j) t.val.val).Nonempty
  · have sub : C j ⊆ C i := fun _ h => mem_iInter.mpr fun k =>
      mem_iInter.mp h ⟨k.val,k.property.trans hij⟩
    have hrev : drop (C j) t.val.val ≤ drop (C i) t.val.val :=
      csSup_le hj fun x hx => le_csSup (hbd _ _) ⟨sub hx.1, hx.2⟩
    rw [le_antisymm hle hrev]
    have hm : drop (C j) t.val.val ∈ C j :=
      (hc j).dirSupClosed inter_subset_left hj (by
        intro x hx y hy
        exact (le_total x y).elim (fun h => ⟨y,hy,h,le_rfl⟩) (fun h => ⟨x,hx,le_rfl,h⟩))
        (isLUB_csSup hj (hbd _ _))
    exact mem_iInter.mp hm ⟨i,hij⟩
  · have h := hw.trans_le hle
    simp [drop, not_nonempty_iff_eq_empty.mp hj] at h

theorem large_club_guess (hχ : χ.IsRegular) (hσ : σ.IsRegular) (hτ : τ.IsRegular)
    (hcs : χ < σ) (hst : σ < τ) :
    ∃ H : Point τ → Set (Point τ), ∀ C, IsClub C →
      ∃ δ, χ ≤ #(H δ) ∧ H δ ⊆ C := by
  let S := {δ : Point τ | Order.cof (Iio δ) = χ}
  have hs : PcfProject.Stationary S := by
    intro C hC
    obtain ⟨δ,hδ,hl⟩ := club_cof_point hχ hτ (hcs.trans hst) hC
    exact ⟨δ,hδ,strictLimitPoints_subset_of_dirSupClosed hC.dirSupClosed hl⟩
  obtain ⟨H,hH⟩ := stationary_drop_guess hσ hτ hcs hst hs (fun _ h => h)
  refine ⟨H,fun C hC => ?_⟩
  obtain ⟨δ,hδ,hsub,hl,he⟩ := hH C hC
  let f : H δ → Iio δ := fun z => ⟨z.val,hsub z.property⟩
  have co : IsCofinal (range f) := by
    intro x
    obtain ⟨y,hy,hxy,_⟩ := hl.2 _ x.property
    exact ⟨f ⟨y,hy⟩,mem_range_self _,hxy.le⟩
  exact ⟨δ,(show Order.cof (Iio δ) = χ from hδ).ge.trans
    ((Order.cof_le co).trans mk_range_le),he⟩

end InfinitaryCombinatorics.PCF
