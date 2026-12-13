import InfinitaryCombinatorics.Principles.Coherence

/-! Jensen square and its width variants. All clubs and families live on
the same ground order. The bound is on order type, including at singular κ. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]
variable {κ μ ν : Cardinal.{u}}

def SquareSystem (κ : Cardinal.{u}) (F : X → Set (Set X)) : Prop :=
  ∀ x ∈ PcfProject.StrictLimitPoints (univ : Set X),
    (F x).Nonempty ∧ ∀ c ∈ F x, ClubBelow c x ∧ typeLT c ≤ κ.ord ∧
      ∀ y < x, y ∈ PcfProject.StrictLimitPoints c → c ∩ Iio y ∈ F y

def SquareWidth (κ : Cardinal.{u}) (bound : Cardinal.{u} → Prop) (X : Type u)
    [LinearOrder X] [WellFoundedLT X] : Prop :=
  ∃ F : X → Set (Set X), SquareSystem κ F ∧
    ∀ x ∈ PcfProject.StrictLimitPoints (univ : Set X), bound #(F x)

abbrev SquareAtMost (κ μ : Cardinal.{u}) :=
  SquareWidth κ (· ≤ μ) (Order.succ κ).ord.ToType

abbrev SquareLT (κ μ : Cardinal.{u}) :=
  SquareWidth κ (· < μ) (Order.succ κ).ord.ToType

abbrev WeakSquare (κ : Cardinal.{u}) := SquareAtMost κ κ

def JensenSquare (κ : Cardinal.{u}) : Prop :=
  ∃ C : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType, CoherentClubs C ∧
    ∀ x ∈ PcfProject.StrictLimitPoints univ, typeLT (C x) ≤ κ.ord

theorem SquareAtMost.mono (h : SquareAtMost κ μ) (hle : μ ≤ ν) : SquareAtMost κ ν := by
  obtain ⟨F,hF,hw⟩ := h
  exact ⟨F,hF,fun x hx => (hw x hx).trans hle⟩

theorem squareLT_succ_iff : SquareLT κ (Order.succ μ) ↔ SquareAtMost κ μ := by
  simp only [SquareLT, SquareAtMost, SquareWidth, Order.lt_succ_iff]

theorem jensenSquare_iff : JensenSquare κ ↔ SquareAtMost κ 1 := by
  constructor
  · rintro ⟨C,hC,ht⟩
    refine ⟨fun x => {C x}, fun x hx => ⟨singleton_nonempty _, ?_⟩, fun x _ => (mk_singleton _).le⟩
    rintro c (rfl : c = C x)
    exact ⟨hC.1 x hx, ht x hx, fun y hy ha => (hC.2 x hx y hy ha).symm⟩
  · rintro ⟨F,hF,hw⟩
    classical
    let C := fun x => if h : (F x).Nonempty then h.choose else ∅
    have hm (x) (hx : x ∈ PcfProject.StrictLimitPoints univ) : C x ∈ F x := by
      simp only [C, dif_pos (hF x hx).1]
      exact (hF x hx).1.choose_spec
    have hc := fun x hx => (hF x hx).2 _ (hm x hx)
    refine ⟨C,⟨fun x hx => (hc x hx).1, ?_⟩, fun x hx => (hc x hx).2.1⟩
    intro x hx y hy ha
    have hi := PcfProject.strictLimitPoints_mono (subset_univ _) ha
    exact (mk_le_one_iff_set_subsingleton.mp (hw y hi)) (hm y hi) ((hc x hx).2.2 y hy ha)

theorem JensenSquare.weak (h : JensenSquare κ) (hk : ℵ₀ ≤ κ) : WeakSquare κ :=
  (jensenSquare_iff.mp h).mono (one_lt_aleph0.le.trans hk)

/-- A thread would pass through a point with κ predecessors in the thread.
The next accumulation point would have a club of order type strictly above κ. -/
theorem SquareSystem.no_thread [NoMaxOrder X] [Nonempty X] {F : X → Set (Set X)}
    (hs : SquareSystem κ F) (hk : ℵ₀ ≤ κ) (hc : κ < Order.cof X)
    {D : Set X} (hd : IsClub D)
    (ht : ∀ x ∈ PcfProject.StrictLimitPoints D, D ∩ Iio x ∈ F x) : False := by
  have ho : κ.ord < typeLT D := by
    apply lt_of_lt_of_le (ord_lt_ord.mpr (hc.trans_le (Order.cof_le hd.isCofinal)))
    simpa using (ord_card_le (typeLT D))
  obtain ⟨y,hy⟩ := typein_surj _ ho
  obtain ⟨z,hz⟩ := exists_gt y.val
  obtain ⟨x,hx,hzx⟩ := (PcfProject.strictLimitPoints_isClub
    (hk.trans_lt hc).ne' hd.isCofinal).isCofinal z
  have hyx := hz.trans_le hzx
  have hb := ((hs x (PcfProject.strictLimitPoints_mono (subset_univ D) hx)).2 _ (ht x hx)).2.1
  let a : ↥(D ∩ Iio x) := ⟨y, y.property, hyx⟩
  have aux {S : Type u} [LinearOrder S] [WellFoundedLT S] (t : S)
      (h : typeLT S ≤ κ.ord) : #(Iio t) < κ :=
    lt_ord.mp ((typein_lt_type LT.lt t).trans_le h)
  have hlt := aux a hb
  have he : #(Iio y) = κ := congrArg Ordinal.card hy |>.trans (card_ord κ)
  apply hlt.not_ge
  rw [← he]
  exact ⟨⟨fun b => ⟨⟨b.val,b.val.property,lt_trans (show b.val.val < y.val from b.property) hyx⟩,
    b.property⟩, fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : Iio a => t.val.val) h))⟩⟩

theorem JensenSquare.squareOn (h : JensenSquare κ) (hk : ℵ₀ ≤ κ) :
    SquareOn (Order.succ κ).ord.ToType := by
  obtain ⟨C,hC,ht⟩ := h
  refine ⟨C,hC,?_⟩
  rintro ⟨D,hd,hT⟩
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  have hs : SquareSystem κ (fun x => {C x}) := by
    refine fun x hx => ⟨singleton_nonempty _, ?_⟩
    rintro c (rfl : c = C x)
    exact ⟨hC.1 x hx,ht x hx,fun y hy ha => (hC.2 x hx y hy ha).symm⟩
  apply hs.no_thread hk _ hd (fun x hx => (hT x hx).symm)
  rw [← Ordinal.cof_type, type_toType, (isRegular_succ hk).cof_ord]
  exact Order.lt_succ _

/-- Traces include the original club at its own level. -/
def SquareTraces (C : X → Set X) (x : X) : Set (Set X) :=
  {s | ∃ z ∈ PcfProject.StrictLimitPoints (univ : Set X), x ≤ z ∧
    x ∈ PcfProject.StrictLimitPoints (C z) ∧ s = C z ∩ Iio x}

omit [WellFoundedLT X] in
theorem ClubBelow.trace {c : Set X} {x z : X} (hc : ClubBelow c z)
    (hle : x ≤ z) (hx : x ∈ PcfProject.StrictLimitPoints c) : ClubBelow (c ∩ Iio x) x := by
  refine ⟨inter_subset_right, ⟨hx.1, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨t,ht,hy',ht'⟩ := hx.2 y hy
    exact ⟨t,⟨ht,ht'⟩,hy',ht'⟩
  · intro y hy ha
    exact ⟨hc.2.2 y (hy.trans_le hle) (PcfProject.strictLimitPoints_mono inter_subset_left ha),hy⟩

/-- One club per limit with few distinct traces suffices. Closing under
traces recovers coherence without a second increase in width. -/
theorem squareWidth_iff_traces {p : Cardinal.{u} → Prop}
    (hp : ∀ a b, a ≤ b → p b → p a) :
    SquareWidth κ p X ↔ ∃ C : X → Set X, ∀ x ∈ PcfProject.StrictLimitPoints univ,
      ClubBelow (C x) x ∧ typeLT (C x) ≤ κ.ord ∧ p #(SquareTraces C x) := by
  classical
  constructor
  · rintro ⟨F,hF,hw⟩
    let C := fun x => if h : (F x).Nonempty then h.choose else ∅
    have hm (x) (hx : x ∈ PcfProject.StrictLimitPoints univ) : C x ∈ F x := by
      simp only [C, dif_pos (hF x hx).1]
      exact (hF x hx).1.choose_spec
    have hc := fun x hx => (hF x hx).2 _ (hm x hx)
    refine ⟨C,fun x hx => ⟨(hc x hx).1,(hc x hx).2.1,hp _ _ (mk_le_mk_of_subset ?_) (hw x hx)⟩⟩
    rintro _ ⟨z,hz,hxz,ha,rfl⟩
    rcases hxz.eq_or_lt with rfl | h
    · rw [inter_eq_self_of_subset_left (hc x hx).1.1]; exact hm x hx
    · exact (hc z hz).2.2 x h ha
  · rintro ⟨C,hC⟩
    refine ⟨SquareTraces C, ?_, fun x hx => (hC x hx).2.2⟩
    intro x hx
    refine ⟨⟨_,x,hx,le_rfl,(hC x hx).1.2.1,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,hxz,ha,rfl⟩
    refine ⟨(hC z hz).1.trace hxz ha, (type_mono inter_subset_left).trans (hC z hz).2.1, ?_⟩
    intro y hy hl
    exact ⟨z,hz,hy.le.trans hxz,PcfProject.strictLimitPoints_mono inter_subset_left hl,
      by rw [inter_assoc, inter_eq_self_of_subset_right (Iio_subset_Iio hy.le)]⟩

theorem weakSquare_iff_traces :
    WeakSquare κ ↔ ∃ C : (Order.succ κ).ord.ToType → Set (Order.succ κ).ord.ToType,
      ∀ x ∈ PcfProject.StrictLimitPoints univ,
        ClubBelow (C x) x ∧ typeLT (C x) ≤ κ.ord ∧ #(SquareTraces C x) ≤ κ :=
  squareWidth_iff_traces (fun _ _ h h' => h.trans h')

end InfinitaryCombinatorics
