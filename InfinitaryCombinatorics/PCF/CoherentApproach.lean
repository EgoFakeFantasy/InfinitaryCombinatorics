import InfinitaryCombinatorics.PCF.RecordPrefixes

/-!
# Coherence at nonaccumulation points

Shelah, Sh:420, Claim 1.3(1). We close the successor rows obtained
by recording prefixes, without raising their minimal order type.
Coherence is required at the nonaccumulation points, not the limit
points used in the square principles.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] {κ χ : Cardinal.{u}}

/-- Close a row below its index without adjoining the index itself. -/
def closeRow (R : Set X) (z : X) : Set X := (R ∪ StrictLimitPoints R) ∩ Iio z

theorem closeRow_limit {R : Set X} {z : X} :
    StrictLimitPoints (closeRow R z) ⊆ StrictLimitPoints R := by
  intro x hx
  refine ⟨hx.1,fun t ht => ?_⟩
  obtain ⟨y,hy,hty,hyx⟩ := hx.2 t ht
  rcases hy.1 with h|h
  · exact ⟨y,h,hty,hyx⟩
  obtain ⟨w,hw,htw,hwy⟩ := h.2 _ hty
  exact ⟨w,hw,htw,hwy.trans hyx⟩

theorem closeRow_cut (R : Set X) {y z : X} (h : y < z) :
    closeRow (R ∩ Iio y) y = closeRow R z ∩ Iio y := by
  ext x
  constructor
  · exact fun e => ⟨⟨e.1.imp (fun a => a.1)
      (fun a => strictLimitPoints_mono inter_subset_left a),lt_trans e.2 h⟩,e.2⟩
  · rintro ⟨⟨hx,_⟩,hy⟩
    refine ⟨hx.imp (fun e => ⟨e,hy⟩) ?_,hy⟩
    intro he
    refine ⟨he.1,fun t ht => ?_⟩
    obtain ⟨w,hw,htw,hwx⟩ := he.2 _ ht
    exact ⟨w,⟨hw,hwx.trans hy⟩,htw,hwx⟩

/-- A strict limit point before y can be injected into the original
row up to and including y, by taking the first point not below it. -/
theorem limit_cut_le [WellFoundedLT X] {R : Set X} {y : X} (hy : y ∈ R) :
    #(StrictLimitPoints R ∩ Iio y : Set X) ≤ #(R ∩ Iic y : Set X) := by
  let L := StrictLimitPoints R ∩ Iio y
  choose f hf hm using fun x : L => wellFounded_lt.has_min
    {t | t ∈ R ∧ x.val ≤ t} ⟨y,hy,(mem_Iio.mp x.property.2).le⟩
  let g : L → (R ∩ Iic y : Set X) := fun x => ⟨f x,(hf x).1,
    not_lt.mp (hm x y ⟨hy,(mem_Iio.mp x.property.2).le⟩)⟩
  have he : StrictMono g := by
    intro x v hxv
    obtain ⟨w,hw,hxw,hwv⟩ := v.property.1.2 _ hxv
    exact (not_lt.mp (hm x w ⟨hw,hxw.le⟩)).trans_lt (hwv.trans_le (hf v).2)
  exact mk_le_of_injective he.injective

/-- Closing a cofinal row of minimal order type does not lengthen it.
Every proper cut still has size strictly below the cofinality. -/
theorem closeRow_type [WellFoundedLT X] {R : Set X} {z : X}
    (hs : R ⊆ Iio z) (hl : z ∈ StrictLimitPoints R)
    (ho : typeLT R = (Order.cof (Iio z)).ord) :
    typeLT (closeRow R z) = (Order.cof (Iio z)).ord := by
  have hsub : R ⊆ closeRow R z := fun _ h => ⟨Or.inl h,hs h⟩
  refine le_antisymm ?_ (row_type_lower inter_subset_right (strictLimitPoints_mono hsub hl))
  have hi : ℵ₀ ≤ Order.cof (Iio z) := by
    obtain ⟨x,hx⟩ := hl.1
    letI : Nonempty (Iio z) := ⟨⟨x,hx⟩⟩
    letI : NoMaxOrder (Iio z) := ⟨fun y => by
      obtain ⟨v,_,hyv,hv⟩ := hl.2 _ y.property
      exact ⟨⟨v,hv⟩,hyv⟩⟩
    exact Order.aleph0_le_cof
  by_contra! h
  obtain ⟨x,hx⟩ := Ordinal.typein_surj _ h
  obtain ⟨y,hy,hxy,hyz⟩ := hl.2 _ x.property.2
  obtain ⟨t,_,hyt,htz⟩ := hl.2 _ hyz
  have ha : #(R ∩ Iio y : Set X) < Order.cof (Iio z) := short_cut hl ho.le hyz
  have hb : #(StrictLimitPoints R ∩ Iio y : Set X) < Order.cof (Iio z) :=
    (limit_cut_le hy).trans_lt ((mk_le_mk_of_subset (show R ∩ Iic y ⊆ R ∩ Iio t from
      fun _ e => ⟨e.1,(mem_Iic.mp e.2).trans_lt hyt⟩)).trans_lt (short_cut hl ho.le htz))
  have hm : #(Iio x) ≤ #((R ∩ Iio y) ∪ (StrictLimitPoints R ∩ Iio y) : Set X) := by
    let f : Iio x → ((R ∩ Iio y) ∪ (StrictLimitPoints R ∩ Iio y) : Set X) :=
      fun w => ⟨w.val.val, (w.val.property.1).imp (fun a => ⟨a,lt_trans w.property hxy⟩)
        (fun a => ⟨a,lt_trans w.property hxy⟩)⟩
    exact mk_le_of_injective (f := f) (fun _ _ e => Subtype.ext (Subtype.ext
      (congrArg (fun t : ((R ∩ Iio y) ∪ (StrictLimitPoints R ∩ Iio y) : Set X) => t.val) e)))
  have hv : typein (α := closeRow R z) (· < ·) x < (Order.cof (Iio z)).ord :=
    Cardinal.lt_ord.mpr (hm.trans_lt ((mk_union_le _ _).trans_lt (add_lt_of_lt hi ha hb)))
  exact hv.ne hx

/-- A sequence of closed sets coherent at every nonaccumulation point,
with all those points successor ordinals. No cofinality is imposed yet. -/
def IsApproachSystem (C : X → Set X) : Prop :=
  ∀ z, C z ⊆ Iio z ∧ (∀ y < z, y ∈ StrictLimitPoints (C z) → y ∈ C z) ∧
    ∀ x ∈ C z, x ∉ StrictLimitPoints (C z) → (∃ v, v ⋖ x) ∧ C x = C z ∩ Iio x

theorem SuccessorRows.close {R : X → Set X} (h : SuccessorRows R) :
    IsApproachSystem (fun z => closeRow (R z) z) := by
  have hsub (z) : R z ⊆ closeRow (R z) z := fun _ e => ⟨Or.inl e,h.1 z e⟩
  refine fun z => ⟨inter_subset_right,fun _ hy he => ⟨Or.inr (closeRow_limit he),hy⟩,?_⟩
  intro x hx hn
  have hr : x ∈ R z := hx.1.resolve_right fun e => hn (strictLimitPoints_mono (hsub z) e)
  obtain ⟨hs,he⟩ := h.2 _ _ hr
  refine ⟨hs,?_⟩
  dsimp only
  rw [he,closeRow_cut _ (show x < z from hx.2)]

/-- Every cut of a cofinal row can be read from the first point of
the row strictly above the cut. That point cannot be an accumulation point. -/
theorem IsApproachSystem.read_cut [WellFoundedLT X] {C : X → Set X}
    (h : IsApproachSystem C) {z : X} (hl : z ∈ StrictLimitPoints (C z))
    {y : X} (hy : y < z) : ∃ t < z, y < t ∧ C t ∩ Iio y = C z ∩ Iio y := by
  obtain ⟨x,hx,hyx,_⟩ := hl.2 _ hy
  obtain ⟨t,⟨ht,hyt⟩,hm⟩ := wellFounded_lt.has_min
    {t | t ∈ C z ∧ y < t} ⟨x,hx,hyx⟩
  have hn : t ∉ StrictLimitPoints (C z) := by
    intro hp
    obtain ⟨b,hb,hyb,hbt⟩ := hp.2 _ hyt
    exact hm b ⟨hb,hyb⟩ hbt
  refine ⟨t,(h z).1 ht,hyt,?_⟩
  rw [((h z).2.2 _ ht hn).2,inter_assoc,
    inter_eq_self_of_subset_right (Iio_subset_Iio hyt.le)]

/-- Shelah, Sh:420, Claim 1.3(1), in both directions. The prefix
identity at x is C(x) = C(z) ∩ x. It is needed only for x in nacc(C(z)). -/
theorem shelahSmall_iff_system (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (S : Set (Point κ)) :
    ShelahSmall S ↔ ∃ C, IsApproachSystem C ∧ ∃ D, IsClub D ∧ ∀ z ∈ S, z ∈ D →
      (Order.cof (Iio z)).ord < typeLT (Iio z) ∧
        z ∈ StrictLimitPoints (C z) ∧ typeLT (C z) = (Order.cof (Iio z)).ord := by
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  constructor
  · intro hs
    obtain ⟨⟨A,hA,E,hE,h⟩,G,hG,hg⟩ := (shelahSmall_iff hk hu S).mp hs
    obtain ⟨R,hr,D,hd,ha⟩ := successorRows_of_list hk hu hA
    refine ⟨_,hr.close,_,(hE.inter hn hG).inter hn hd,fun z hz he => ?_⟩
    have hle : (Order.cof (Iio z)).ord ≤ typeLT (Iio z) := by
      rw [Cardinal.ord_le,Ordinal.card_type]
      exact Order.cof_le_cardinalMk _
    obtain ⟨hc,ho⟩ := ha _ he.2 (h _ he.1.1 hz)
    have hsub : R z ⊆ closeRow (R z) z := fun _ e => ⟨Or.inl e,hr.1 _ e⟩
    exact ⟨hle.lt_of_ne fun eq => hg z he.1.2 ⟨hz,eq⟩,
      strictLimitPoints_mono hsub hc,closeRow_type (hr.1 z) hc ho⟩
  rintro ⟨C,hc,D,hd,h⟩
  let P (t : Point κ) := range (fun y : Iio t => C t ∩ Iio y.val)
  have hp : SmallLevels P := by
    refine fun t => ⟨mk_range_le.trans_lt (initial_small _),?_⟩
    rintro _ ⟨y,rfl⟩ _ e
    exact (hc t).1 e.1
  obtain ⟨Q,hQ,hq⟩ := hp.fill hk hd
  refine ⟨⟨D,hd,fun z hz e => (h z e.1 hz).1.ne e.2⟩,Q,hQ,fun z hz hl ht =>
    hq z hl ht fun he => ?_⟩
  obtain ⟨_,hlim,ho⟩ := h _ hz he
  refine ⟨_,(hc z).1,hlim,ho.trans_lt ht,fun y hy => ?_⟩
  obtain ⟨t,htz,hyt,eq⟩ := hc.read_cut hlim hy
  exact ⟨t,htz,⟨⟨y,hyt⟩,eq⟩⟩

end InfinitaryCombinatorics.PCF
