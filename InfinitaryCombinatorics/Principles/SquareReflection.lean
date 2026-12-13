import InfinitaryCombinatorics.Principles.Square

/-! Stationary thinning by order type. On a constant-type fiber, no two
distinct points can be accumulation points of a common square club. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

def Nonreflecting (T : Set X) : Prop :=
  ∀ z ∈ PcfProject.StrictLimitPoints (univ : Set X), ℵ₀ < Order.cof (Iio z) →
    ¬ Stationary {x : Iio z | x.val ∈ T}

omit [WellFoundedLT X] in
theorem acc_below {z : X} {c : Set X} {x : Iio z}
    (hx : x ∈ PcfProject.StrictLimitPoints {y : Iio z | y.val ∈ c}) :
    x.val ∈ PcfProject.StrictLimitPoints c := by
  obtain ⟨a,ha⟩ := hx.1
  refine ⟨⟨a.val,ha⟩,fun b hb => ?_⟩
  obtain ⟨y,hy,h1,h2⟩ := hx.2 ⟨b,hb.trans x.property⟩ hb
  exact ⟨y.val,hy,h1,h2⟩

theorem CoherentClubs.drop {C : X → Set X} (hc : CoherentClubs C)
    {z : X} (hz : z ∈ PcfProject.StrictLimitPoints univ)
    {x} (hx : x < z) (ha : x ∈ PcfProject.StrictLimitPoints (C z)) :
    typeLT (C x) < typeLT (C z) := by
  let a : C z := ⟨x,(hc.1 z hz).2.2 x hx ha⟩
  rw [hc.2 z hz x hx ha]
  refine lt_of_le_of_lt ?_ (typein_lt_type LT.lt a)
  rw [← type_Iio_lt,type_le_iff']
  exact ⟨⟨⟨fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun i : Iio a => i.val.val) h)⟩,Iff.rfl⟩⟩

theorem CoherentClubs.nonreflecting {C : X → Set X} (hc : CoherentClubs C)
    {T : Set X} (he : ∀ x ∈ T, ∀ y ∈ T, typeLT (C x) = typeLT (C y)) :
    Nonreflecting T := by
  intro z hz hcof hs
  obtain ⟨a,ha⟩ := hz.1
  letI : Nonempty (Iio z) := ⟨⟨a,ha⟩⟩
  letI : NoMaxOrder (Iio z) := ⟨fun x => by
    obtain ⟨y,_,h1,h2⟩ := hz.2 _ x.property
    exact ⟨⟨y,h2⟩,h1⟩⟩
  have hco : IsCofinal {y : Iio z | y.val ∈ C z} := by
    intro x
    obtain ⟨y,hy,h1,h2⟩ := (hc.1 z hz).2.1.2 _ x.property
    exact ⟨⟨y,h2⟩,hy,h1.le⟩
  have ht := hs.inter_club (PcfProject.strictLimitPoints_isClub hcof.ne' hco) hcof.ne'
  have hu := PcfProject.stationary_isCofinal ht
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := hu ⟨a,ha⟩
  obtain ⟨b,hb⟩ := exists_gt x
  obtain ⟨y,⟨hy,hy'⟩,hby⟩ := hu b
  have hxy : x.val < y.val := hb.trans_le hby
  have ha' : x.val ∈ PcfProject.StrictLimitPoints (C y.val) := by
    rw [hc.2 z hz y.val y.property (acc_below hy')]
    have h := acc_below hx'
    refine ⟨h.1,fun t ht => ?_⟩
    obtain ⟨w,hw,h1,h2⟩ := h.2 t ht
    exact ⟨w,⟨hw,h2.trans hxy⟩,h1,h2⟩
  exact (hc.drop (PcfProject.strictLimitPoints_mono (subset_univ _) (acc_below hy'))
    hxy ha').ne (he x.val hx y.val hy)

theorem CoherentClubs.thin [Nonempty X] [NoMaxOrder X] {κ : Cardinal.{u}}
    {C : X → Set X} (hc : CoherentClubs C) (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hb : ∀ x ∈ PcfProject.StrictLimitPoints univ, typeLT (C x) ≤ κ.ord)
    {S : Set X} (hs : Stationary S) :
    ∃ T ⊆ S, Stationary T ∧ Nonreflecting T ∧ T ⊆ PcfProject.StrictLimitPoints univ ∧
      ∀ x ∈ T, ∀ y ∈ T, typeLT (C x) = typeLT (C y) := by
  let o := Order.succ κ.ord
  have hy : #o.ToType < Order.cof X := by
    unfold o
    rw [mk_toType,Order.succ_eq_add_one,card_add_one,card_ord,Cardinal.add_one_eq hk]
    exact hcf
  let f (x : X) := min (typeLT (C x)) κ.ord
  have hr (x) : f x < typeLT o.ToType := by
    rw [type_toType]
    exact (min_le_right _ _).trans_lt (Order.lt_succ _)
  choose c he using fun x => typein_surj _ (hr x)
  have hco := (hk.trans_lt hcf).ne'
  obtain ⟨i,hi⟩ := Stationary.stationary_fiber hco
    (hs.inter_club (PcfProject.strictLimitPoints_isClub hco
      (show IsCofinal (univ : Set X) from fun x => ⟨x,mem_univ _,le_rfl⟩)) hco) c hy
  let T := {x | x ∈ S ∩ PcfProject.StrictLimitPoints univ ∧ c x = i}
  have eq (x) (hx : x ∈ T) : typeLT (C x) = typein LT.lt i := by
    rw [← hx.2,he]
    exact (min_eq_left (hb x hx.1.2)).symm
  have same := fun x hx y hy => (eq x hx).trans (eq y hy).symm
  exact ⟨T,fun _ h => h.1.1,hi,hc.nonreflecting same,fun _ h => h.1.2,same⟩

end InfinitaryCombinatorics
