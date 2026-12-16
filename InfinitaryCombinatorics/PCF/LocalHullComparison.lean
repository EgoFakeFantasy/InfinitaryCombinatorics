import InfinitaryCombinatorics.PCF.AdaptiveHulls

/-!
# Comparing ordinal hulls on the regular coordinates they share

An ordinal formulation of the comparison used in Shelah,
*Cardinal Arithmetic*, IX (Sh:400, 5.1A(1)); compare Sh:430, Claim
1.1. Both hulls use a single binary closure table. We use no satisfaction
predicate or assumption of elementary submodels.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {μ δ : Cardinal.{u}}

/-- The initial ordinal of the cofinality of a point. -/
noncomputable def cofAnchor (y : Point μ) : Point μ :=
  Ordinal.ToType.mk ⟨(Order.cof (Iio y)).ord,ord_lt_ord.mpr
    ((Order.cof_le (show IsCofinal (univ : Set (Iio y)) from
      fun i => ⟨i,mem_univ _,le_rfl⟩)).trans_lt (by
        rw [mk_univ]
        exact initial_small y))⟩

/-- Both ordinal coordinates embed the same initial segment into the ordinals. -/
private theorem point_typein (y : Point μ) :
    Ordinal.typein (α := Point μ) (· < ·) y = (Ordinal.ToType.mk.symm y).val := by
  let e := PrincipalSeg.relIsoTrans (Ordinal.ToType.mk (o := μ.ord)).symm.toRelIsoLT
    (PrincipalSeg.ofElement (· < ·) μ.ord)
  exact congrArg (fun f : @PrincipalSeg (Point μ) Ordinal.{u} (· < ·) (· < ·) => f y)
    (Subsingleton.elim (Ordinal.typein (· < ·)) e)

theorem predecessor_size (y : Point μ) : #(Iio y) =
    (Ordinal.ToType.mk.symm y).val.card := by
  rw [← Ordinal.card_type ((· < ·) : Iio y → Iio y → Prop),Ordinal.type_Iio_lt,
    point_typein]

theorem cofAnchor_card (y : Point μ) :
    #(Iio (cofAnchor y)) = Order.cof (Iio y) := by
  simp only [predecessor_size,cofAnchor,OrderIso.symm_apply_apply,card_ord]

theorem cofAnchor_le (y : Point μ) : cofAnchor y ≤ y := by
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  rw [cofAnchor,OrderIso.symm_apply_apply]
  change (Order.cof (Iio y)).ord ≤ (Ordinal.ToType.mk.symm y).val
  refine (ord_le_ord.mpr ?_).trans (ord_card_le _)
  rw [← predecessor_size]
  exact (Order.cof_le (show IsCofinal (univ : Set (Iio y)) from
    fun i => ⟨i,mem_univ _,le_rfl⟩)).trans_eq mk_univ

theorem cofAnchor_lt_iff (y z : Point μ) :
    z < cofAnchor y ↔ #(Iio z) < Order.cof (Iio y) := by
  rw [predecessor_size,← lt_ord,← Ordinal.ToType.mk.symm.lt_iff_lt,
    cofAnchor,OrderIso.symm_apply_apply]
  rfl

/-- A uniform table. Its diagonal takes cofinality anchors; for
x < y, h y x chooses a code below the anchor and h _ y decodes
that code to a point in [x,y). -/
structure CofinalTable (h : Point μ → Point μ → Point μ) : Prop where
  diagonal : ∀ y, h y y = cofAnchor y
  lower : ∀ y x, x < y → h y x < cofAnchor y
  upper : ∀ y x, x < y → x ≤ h (h y x) y ∧ h (h y x) y < y

theorem cofinalTable_exists (μ : Cardinal.{u}) :
    ∃ h : Point μ → Point μ → Point μ, CofinalTable h := by
  classical
  choose R hR hr using fun y : Point μ => Order.exists_cof_eq (Iio y)
  have eq (y) : Nonempty (R y ≃ Iio (cofAnchor y)) :=
    Cardinal.eq.mp ((hr y).trans (cofAnchor_card y).symm)
  let e y := Classical.choice (eq y)
  choose q hq hle using fun y => hR y
  let p (y x : Point μ) (hx : x < y) := e y ⟨q y ⟨x,hx⟩,hq y _⟩
  let h (y x : Point μ) := if h : x < y then (p y x h).val
    else if h : y < cofAnchor x then ((e x).symm ⟨y,h⟩).val.val else cofAnchor y
  have hlo (y x : Point μ) (hx : x < y) : h y x = (p y x hx).val :=
    dif_pos hx
  refine ⟨h,fun y => ?_,fun y x hx => by rw [hlo _ _ hx]; exact (p y x hx).property,
    fun y x hx => ?_⟩
  · simp only [h,lt_self_iff_false,dif_neg (cofAnchor_le y).not_gt,↓reduceDIte]
  rw [hlo y x hx]
  have hpx : (p y x hx).val < cofAnchor y := (p y x hx).property
  simp only [h,dif_neg (hpx.trans_le (cofAnchor_le _)).asymm,dif_pos hpx,Subtype.coe_eta]
  rw [show (e y).symm (p y x hx) = _ from Equiv.symm_apply_apply _ _]
  exact ⟨hle y ⟨x,hx⟩,(q y ⟨x,hx⟩).property⟩

/-- At a common anchor it suffices that common points are cofinal
in the part of the first hull below that anchor. No comparison at
regulars omitted by the second hull is required. -/
theorem CofinalTable.compare {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    {M N : Set (Point μ)}
    (hm : ∀ y ∈ M, ∀ x ∈ M, h y x ∈ M)
    (hn : ∀ y ∈ N, ∀ x ∈ N, h y x ∈ N)
    (hb : ∀ x, #(Iio x) < δ → x ∈ N)
    (hc : ∀ y ∈ M ∩ N, cofAnchor y = y → δ < #(Iio y) →
      ∀ x ∈ M, x < y → ∃ z ∈ M ∩ N, x ≤ z ∧ z < y) :
    ∀ y ∈ M ∩ N, ∀ x ∈ M, x < y → x ∈ N := by
  intro y
  induction y using (show WellFounded ((· < ·) : Point μ → Point μ → Prop)
    from wellFounded_lt).induction with
  | h y ih =>
    intro hy x hx hxy
    suffices ∃ z ∈ M ∩ N, x ≤ z ∧ z < y by
      obtain ⟨z,hz,hxz,hzy⟩ := this
      rcases hxz.eq_or_lt with rfl | hlt
      · exact hz.2
      exact ih _ hzy hz x hx hlt
    rcases (cofAnchor_le y).eq_or_lt with ha | ha
    · by_cases hδ : δ < #(Iio y)
      · exact hc _ hy ha hδ _ hx hxy
      have hl := (cofAnchor_lt_iff y x).mp (hxy.trans_eq ha.symm)
      rw [← cofAnchor_card,ha] at hl
      exact ⟨x,⟨hx,hb _ (hl.trans_le (le_of_not_gt hδ))⟩,le_rfl,hxy⟩
    have hy' : cofAnchor y ∈ M ∩ N := by
      rw [← hh.diagonal]
      exact ⟨hm _ hy.1 _ hy.1,hn _ hy.2 _ hy.2⟩
    have hc' := hm _ hy.1 _ hx
    have hmem := ih _ ha hy' _ hc' (hh.lower _ _ hxy)
    exact ⟨_,⟨hm _ hc' _ hy.1,hn _ hmem _ hy.2⟩,hh.upper _ _ hxy⟩

theorem CofinalTable.subset {h : Point μ → Point μ → Point μ} (hh : CofinalTable h)
    {M N : Set (Point μ)}
    (hm : ∀ y ∈ M, ∀ x ∈ M, h y x ∈ M)
    (hn : ∀ y ∈ N, ∀ x ∈ N, h y x ∈ N)
    (hb : ∀ x, #(Iio x) < δ → x ∈ N)
    (hu : IsCofinal (M ∩ N))
    (hc : ∀ y ∈ M ∩ N, cofAnchor y = y → δ < #(Iio y) →
      ∀ x ∈ M, x < y → ∃ z ∈ M ∩ N, x ≤ z ∧ z < y) :
    M ⊆ N := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hu x
  rcases hxy.eq_or_lt with rfl | hlt
  · exact hy.2
  exact hh.compare hm hn hb hc _ hy _ hx hlt

/-- Nontrivial fixed anchors really are regular: the index set in
the local comparison need not include any singular ordinal. -/
theorem cofAnchor_regular {y : Point μ} (h : cofAnchor y = y)
    (hin : ℵ₀ ≤ #(Iio y)) : (#(Iio y)).IsRegular := by
  have he := cofAnchor_card y
  rw [h] at he
  exact ⟨hin,by rw [he,Order.cof_ord_cof]⟩

/-- Exact range of the fixed anchors. In particular every regular
below μ has a unique canonical label. -/
theorem cofAnchor_key {κ : Cardinal.{u}} (hk : κ.IsRegular) (hκ : κ < μ) :
    ∃! y : Point μ, cofAnchor y = y ∧ #(Iio y) = κ := by
  let y : Point μ := Ordinal.ToType.mk ⟨κ.ord,ord_lt_ord.mpr hκ⟩
  have hy : (Ordinal.ToType.mk.symm y).val = κ.ord := by simp [y]
  have hco : Order.cof (Iio y) = κ := by
    rw [← Ordinal.cof_type,Ordinal.type_Iio_lt,point_typein]
    exact (congrArg Ordinal.cof hy).trans hk.cof_ord
  refine ⟨y,⟨?_,by rw [predecessor_size,hy,card_ord]⟩,?_⟩
  · apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp only [cofAnchor,OrderIso.symm_apply_apply,hy,hco]
  rintro z ⟨hz,hcard⟩
  have he := cofAnchor_card z
  rw [hz,hcard] at he
  apply Ordinal.ToType.mk.symm.injective
  apply Subtype.ext
  rw [← hz]
  simp only [cofAnchor,OrderIso.symm_apply_apply,hy,he.symm]

end InfinitaryCombinatorics.PCF
