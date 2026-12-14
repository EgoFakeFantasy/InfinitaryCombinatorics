import InfinitaryCombinatorics.PCF.SingularScales

/-!
# Very good scales obstruct simultaneous stationary reflection

Cummings, Foreman and Magidor, *Squares, scales and stationary reflection*,
Theorem 5 and Remark 3.12. We require very good points only on a club,
so the stationary sets are first restricted to that same club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X I : Type u} [LinearOrder X] [LinearOrder I]
  {a : I → Cardinal.{u}} {f : X → Section a} {T D : Set X}
  {κ : Cardinal.{u}} {δ : X}

/-- Every eligible point, without a club exception (CFM Definition 3.11). -/
def EverywhereVeryGood (f : X → Section a) : Prop :=
  ∀ δ, #I < Order.cof (Iio δ) → VeryGoodAt f δ

theorem EverywhereVeryGood.veryGood (h : EverywhereVeryGood f) : VeryGoodScale f :=
  ⟨univ,IsClub.univ,fun δ _ => h δ⟩

/-- Stationarity of the trace on the actual initial segment. -/
def ReflectsAt (T : Set X) (δ : X) : Prop :=
  Stationary {x : Iio δ | x.val ∈ T}

/-- For every family there exists a common reflection point of
cofinality at least `ν` (CFM Definition 3.3(4)). -/
def Simultaneous (ι : Type u) (T : Set X) (ν : Cardinal.{u}) : Prop :=
  ∀ S : ι → Set X, (∀ i, S i ⊆ T ∧ Stationary (S i)) →
    ∃ δ, ν ≤ Order.cof (Iio δ) ∧ ∀ i, ReflectsAt (S i) δ

theorem initial_limit (hd : 1 < Order.cof (Iio δ)) :
    Nonempty (Iio δ) ∧ NoMaxOrder (Iio δ) := by
  letI : Nonempty (Iio δ) := mk_ne_zero_iff.mp
    ((zero_lt_one.trans hd).trans_le (Order.cof_le_cardinalMk _)).ne'
  letI : NoTopOrder (Iio δ) := Order.one_lt_cof_iff.mp hd
  exact ⟨inferInstance,NoTopOrder.to_noMaxOrder _⟩

theorem initial_acc (hd : 1 < Order.cof (Iio δ)) {s : Set X}
    (hu : IsCofinal {x : Iio δ | x.val ∈ s}) : δ ∈ PcfProject.StrictLimitPoints s := by
  obtain ⟨⟨x⟩,h⟩ := initial_limit hd
  letI := h
  refine ⟨⟨x.val,x.property⟩,fun b hb => ?_⟩
  obtain ⟨y,hy⟩ := exists_gt (⟨b,hb⟩ : Iio δ)
  obtain ⟨z,hz,hyz⟩ := hu y
  exact ⟨z.val,hz,hy.trans_le hyz,z.property⟩

theorem ReflectsAt.mem_club (hr : ReflectsAt T δ) (hd : 1 < Order.cof (Iio δ))
    (hD : IsClub D) (hT : T ⊆ D) : δ ∈ D :=
  PcfProject.strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed
    (PcfProject.strictLimitPoints_mono hT (initial_acc hd (PcfProject.stationary_isCofinal hr)))

variable [WellFoundedLT X]

/-- At sufficiently late coordinates, no fiber of the corresponding
column reflects at this very good point. -/
theorem VeryGoodAt.no_fibers (h : VeryGoodAt f δ) (hd : ℵ₀ < Order.cof (Iio δ)) :
    ∃ i, ∀ j ≥ i, ∀ t : Point (a j), ∀ S : Set X, (∀ x ∈ S, f x j = t) → ¬ ReflectsAt S δ := by
  obtain ⟨hne,hnm⟩ := initial_limit (one_lt_aleph0.trans hd)
  letI := hne
  letI := hnm
  obtain ⟨C,hc,i,hi⟩ := h
  refine ⟨i,fun j hj t S hs hr => ?_⟩
  have hu := PcfProject.stationary_isCofinal (Stationary.inter_club hr hc hd.ne')
  obtain ⟨x,⟨hx,hx'⟩,_⟩ := hu (Classical.arbitrary _)
  obtain ⟨b,hb⟩ := exists_gt x
  obtain ⟨y,⟨hy,hy'⟩,hby⟩ := hu b
  exact (hi x hx' y hy' (hb.trans_le hby) j hj).ne ((hs _ hx).trans (hs _ hy).symm)

/-- Remark 3.12, with an explicit bound at *each* potential reflection
point. One stationary family works at all points. -/
theorem VeryGoodScale.reflection_obstruction (h : VeryGoodScale f)
    (hc : ℵ₀ < Order.cof X) (hl : ℵ₀ ≤ #I) (ha : ∀ i, a i < Order.cof X)
    (ht : Stationary T) :
    ∃ S : I → Set X, (∀ i, S i ⊆ T ∧ Stationary (S i)) ∧
      ∀ δ, #I < Order.cof (Iio δ) → ∃ i, ∀ j ≥ i, ¬ ReflectsAt (S j) δ := by
  obtain ⟨D,hd,hv⟩ := h
  choose t hs using fun i => Stationary.stationary_fiber hc.ne' (ht.inter_club hd hc.ne')
    (fun x => f x i) ((mk_ord_toType _).trans_lt (ha i))
  let S (i) := {x | x ∈ T ∩ D ∧ f x i = t i}
  refine ⟨S,fun i => ⟨fun _ hx => hx.1.1,hs i⟩,fun δ hδ => ?_⟩
  have hu := hl.trans_lt hδ
  by_cases hm : δ ∈ D
  · obtain ⟨i,hi⟩ := (hv _ hm hδ).no_fibers hu
    exact ⟨i,fun j hj => hi j hj (t j) (S j) (fun _ hx => hx.2)⟩
  haveI : Nonempty I := mk_ne_zero_iff.mp (aleph0_pos.trans_le hl).ne'
  exact ⟨Classical.arbitrary _,fun j _ hr =>
    hm (hr.mem_club (one_lt_aleph0.trans hu) hd (fun _ hx => hx.1.2))⟩

/-- In the original indexing by `cf κ`, every high point reflects
strictly fewer than `cf κ` of the chosen sets (counting indices).
This does not rule out every shorter simultaneous reflection. -/
theorem TailScale.few_reflections {b : Point κ.ord.cof → Cardinal.{u}}
    (F : TailScale b (Point (Order.succ κ))) (hk : κ.IsSingular) (hb : Factors b κ)
    (hv : VeryGoodScale F.seq) {U : Set (Point (Order.succ κ))} (hu : Stationary U) :
    ∃ S : Point κ.ord.cof → Set (Point (Order.succ κ)),
      (∀ i, S i ⊆ U ∧ Stationary (S i)) ∧
      ∀ δ, κ.ord.cof < Order.cof (Iio δ) →
        #{i | ReflectsAt (S i) δ} < κ.ord.cof := by
  have hr := isRegular_succ hk.aleph0_le
  have hc : Order.cof (Point (Order.succ κ)) = Order.succ κ :=
    (Ordinal.cof_toType _).trans hr.cof_ord
  obtain ⟨S,hS,hn⟩ := hv.reflection_obstruction
    ((hk.aleph0_le.trans_lt (Order.lt_succ κ)).trans_eq hc.symm) (hb.large_index hk.aleph0_le)
    (fun i => ((hb.below i).trans (Order.lt_succ _)).trans_eq hc.symm) hu
  refine ⟨S,hS,fun δ hδ => ?_⟩
  obtain ⟨i,hi⟩ := hn δ ((mk_ord_toType _).trans_lt hδ)
  exact lt_of_le_of_lt (mk_le_mk_of_subset
    (show {j | ReflectsAt (S j) δ} ⊆ Iio i from
      fun j hj => lt_of_not_ge fun h => hi _ h hj)) (initial_small i)

/-- CFM Theorem 5 in its exact successor-cardinal setting. No
restriction on the cofinalities of the points in `T` is imposed. -/
theorem TailScale.not_simultaneous {b : Point κ.ord.cof → Cardinal.{u}}
    (F : TailScale b (Point (Order.succ κ))) (hk : κ.IsSingular) (hb : Factors b κ)
    (hv : VeryGoodScale F.seq) {U : Set (Point (Order.succ κ))} (hu : Stationary U) :
    ¬ Simultaneous (Point κ.ord.cof) U (Order.succ κ.ord.cof) := by
  obtain ⟨S,hS,hn⟩ := F.few_reflections hk hb hv hu
  intro h
  obtain ⟨δ,hδ,hs⟩ := h S hS
  have he : {i | ReflectsAt (S i) δ} = Set.univ := Set.eq_univ_of_forall hs
  have hlt := hn δ (Order.succ_le_iff.mp hδ)
  rw [he,Cardinal.mk_univ,mk_ord_toType] at hlt
  exact lt_irrefl _ hlt

/-- Full square gives the simultaneous-reflection obstruction directly,
without imposing any cardinal arithmetic hypothesis. -/
theorem not_simultaneous_of_square (hk : κ.IsSingular) (hs : JensenSquare κ)
    {U : Set (Point (Order.succ κ))} (hu : Stationary U) :
    ¬ Simultaneous (Point κ.ord.cof) U (Order.succ κ.ord.cof) := by
  obtain ⟨_,_,hb,F,hf⟩ := singular_veryGood_of_square hk hs
  exact F.not_simultaneous hk hb hf hu

end InfinitaryCombinatorics.PCF
