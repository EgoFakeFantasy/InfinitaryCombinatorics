import InfinitaryCombinatorics.PCF.CoherentApproach

/-!
# Normality of I[κ] and bad points of scales

Shelah, Sh:420, Claim 1.3(2). Include the nonstationarity of regular
points in every operation. The ideal may be improper. At a successor
the restriction of the ideal to the bad points of any tail scale with
cofinal regular factors is exactly the nonstationary ideal there.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {κ μ θ : Cardinal.{u}} (hk : κ.IsRegular) (hu : ℵ₀ < κ)

include hk hu

theorem shelahSmall_of_ns {S : Set (Point κ)} (hs : PcfProject.Nonstationary S) :
    ShelahSmall S :=
  (shelahSmall_iff hk hu S).mpr ⟨approachabilitySmall_of_ns S hs,
    PcfProject.nonstationary_mono (fun _ h => h.1) hs⟩

theorem shelahSmall_diagonal (f : Point κ → Set (Point κ))
    (hf : ∀ t, ShelahSmall (f t)) :
    ShelahSmall {z | ∃ t < z, z ∈ f t} := by
  letI := Cardinal.noMaxOrder hk.aleph0_le
  haveI : Infinite (Point κ) := aleph0_le_mk_iff.mp (hu.le.trans_eq (mk_ord_toType _).symm)
  have hc : ℵ₀ < Order.cof (Point κ) :=
    hu.trans_eq ((Ordinal.cof_toType _).trans hk.cof_ord).symm
  have hi (x : Point κ) : #(Iic x) < Order.cof (Point κ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular hk x)
  have h t := (shelahSmall_iff hk hu _).mp (hf t)
  refine (shelahSmall_iff hk hu _).mpr ⟨approachability_diagonal hc hi f
    (fun t => (h t).1),?_⟩
  let g (t : Point κ) := {z | z ∈ f t ∧ (Order.cof (Iio z)).ord = typeLT (Iio z)}
  refine PcfProject.nonstationary_mono (T := {z | ∃ t < z, z ∈ g t}) ?_
    (Stationary.ns_normal hc.ne' hi g (fun t => (h t).2))
  rintro z ⟨⟨t,ht,he⟩,hq⟩
  exact ⟨t,ht,he,hq⟩

theorem shelahSmall_union {ι : Type u} (hi : #ι < κ)
    (f : ι → Set (Point κ)) (hf : ∀ t, ShelahSmall (f t)) :
    ShelahSmall (⋃ t, f t) := by
  letI := Cardinal.noMaxOrder hk.aleph0_le
  haveI : Infinite (Point κ) := aleph0_le_mk_iff.mp (hu.le.trans_eq (mk_ord_toType _).symm)
  have he : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hk.cof_ord
  have hc : ℵ₀ < Order.cof (Point κ) := hu.trans_eq he.symm
  have hs (x : Point κ) : #(Iic x) < Order.cof (Point κ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular hk x)
  have h t := (shelahSmall_iff hk hu _).mp (hf t)
  have hi' := hi.trans_eq he.symm
  refine (shelahSmall_iff hk hu _).mpr ⟨approachability_union hc hs hi' f
    (fun t => (h t).1),?_⟩
  let g (t : ι) := {z | z ∈ f t ∧ (Order.cof (Iio z)).ord = typeLT (Iio z)}
  refine PcfProject.nonstationary_mono (T := ⋃ t, g t) ?_
    (Stationary.ns_complete hc.ne' hi' g (fun t => (h t).2))
  rintro z ⟨hz,hq⟩
  obtain ⟨t,ht⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨t,ht,hq⟩

/-- The actual family-of-levels ideal, without a properness assumption. -/
def shelahIdeal : SetIdeal (Point κ) where
  Small s := ShelahSmall {z | s z}
  empty_small := by
    obtain ⟨x⟩ := point_nonempty hk
    exact shelahSmall_of_ns hk hu ⟨Ici x,PcfProject.isClub_Ici _,fun _ _ => id⟩
  subset_small := by
    rintro _ _ ⟨h,P,hp,hd⟩ e
    refine ⟨PcfProject.nonstationary_mono ?_ h,P,hp,fun z hz => hd z (e _ hz)⟩
    exact fun x he => ⟨e x he.1,he.2⟩
  union_small := by
    intro s t hs ht
    let A : Set (Set (Point κ)) := {{x | s x},{x | t x}}
    have hA : A.Finite := (finite_singleton _).insert _
    have h (a : A) : ShelahSmall a.val := by
      rcases mem_insert_iff.mp a.property with ha|ha
      · rw [ha]; exact hs
      · rw [mem_singleton_iff.mp ha]; exact ht
    have eq : {x | s x ∨ t x} = ⋃ a : A, a.val := by
      ext x
      simp [A]
    rw [eq]
    exact shelahSmall_union hk hu ((lt_aleph0_iff_finite.mpr hA.to_subtype).trans hu)
      _ h

theorem shelah_normal : SetIdeal.Normal (shelahIdeal hk hu) :=
  shelahSmall_diagonal hk hu

theorem shelah_complete : SetIdeal.CompleteBelow (shelahIdeal hk hu) κ :=
  fun _ h => shelahSmall_union hk hu h

omit hk hu

variable {I : Type u} [LinearOrder I] {a : I → Cardinal.{u}}
  (F : TailScale a (Point (Order.succ μ))) (hm : ℵ₀ ≤ μ) (ha : Factors a μ)

include hm ha

/-- On an I[μ⁺]-small domain the bad points form a nonstationary set.
This is local and does not require that the whole scale be good. -/
theorem TailScale.bad_inter_shelahSmall {S : Set (Point (Order.succ μ))}
    (hs : ShelahSmall S) :
    PcfProject.Nonstationary {z | z ∈ S ∧ BadAt F.seq z} := by
  letI := point_nonempty (isRegular_succ hm)
  letI := Cardinal.noMaxOrder (isRegular_succ hm).aleph0_le
  obtain ⟨A,_,D,hd,hD⟩ := (shelahSmall_succ_iff hm S).mp hs
  have hc : μ < Order.cof (Point (Order.succ μ)) :=
    (Order.lt_succ _).trans_eq ((Ordinal.cof_toType _).trans (isRegular_succ hm).cof_ord).symm
  have hi (x : Point (Order.succ μ)) : #(Iio x) ≤ μ :=
    Order.lt_succ_iff.mp (initial_small x)
  obtain ⟨E,he,hE⟩ := F.club_good_of_approachable ha hm hc hi A
  exact ⟨_,hd.inter (hm.trans_lt hc).ne' he,fun z hz h =>
    h.2.2 (hE z hz.2 (hD z hz.1 h.1) h.2.1)⟩

/-- The two ideals agree on all subsets of the bad points. -/
theorem TailScale.shelahSmall_iff_ns_on_bad {S : Set (Point (Order.succ μ))}
    (h : ∀ z ∈ S, BadAt F.seq z) : ShelahSmall S ↔ PcfProject.Nonstationary S := by
  refine ⟨fun hs => PcfProject.nonstationary_mono ?_ (F.bad_inter_shelahSmall hm ha hs),
    shelahSmall_of_ns (isRegular_succ hm) (hm.trans_lt (Order.lt_succ _))⟩
  exact fun z hz => ⟨hz,h z hz⟩

theorem TailScale.badScale_iff_positive :
    BadScale F.seq ↔ SetIdeal.Positive (shelahIdeal (isRegular_succ hm)
      (hm.trans_lt (Order.lt_succ _))) {z | BadAt F.seq z} := by
  change BadScale F.seq ↔ ¬ ShelahSmall {z | BadAt F.seq z}
  rw [F.shelahSmall_iff_ns_on_bad hm ha (S := {z | BadAt F.seq z}) (fun _ h => h),
    PcfProject.nonstationary_iff_not_stationary,not_not]
  exact bad_iff_stationary F.seq

/-- The bad fiber supplied by algebraic transfer is positive for the
approachability ideal, not merely stationary. -/
theorem TailScale.positive_bad_of_transfer (hr : θ.IsRegular) (hi : #I < θ) (ht : θ ≤ μ)
    (h : OrderedTransfer (Point (Order.succ μ)) I μ θ) :
    SetIdeal.Positive (shelahIdeal (isRegular_succ hm) (hm.trans_lt (Order.lt_succ _)))
      {z | Order.cof (Iio z) = θ ∧ BadAt F.seq z} := by
  letI := point_nonempty (isRegular_succ hm)
  letI := Cardinal.noMaxOrder (isRegular_succ hm).aleph0_le
  have hc : μ < Order.cof (Point (Order.succ μ)) :=
    (Order.lt_succ _).trans_eq ((Ordinal.cof_toType _).trans (isRegular_succ hm).cof_ord).symm
  have hb := F.stationary_bad_of_transfer (fun i => (ha.below i).le)
    ((Order.le_succ _).trans_eq (mk_ord_toType _).symm) hr hi (ht.trans_lt hc) h
  change ¬ ShelahSmall {z | Order.cof (Iio z) = θ ∧ BadAt F.seq z}
  rw [F.shelahSmall_iff_ns_on_bad hm ha
    (S := {z | Order.cof (Iio z) = θ ∧ BadAt F.seq z}) (fun _ e => e.2),
    PcfProject.nonstationary_iff_not_stationary,not_not]
  exact hb

/-- Any regressive labeling of a bad scale's bad points has a fiber
that defeats every closed nonaccumulation-coherent approach system. -/
theorem TailScale.bad_fiber_against_systems (hb : BadScale F.seq)
    (f : Point (Order.succ μ) → Point (Order.succ μ))
    (hf : ∀ z, BadAt F.seq z → f z < z) :
    ∃ i, ∀ C, IsApproachSystem C → ∀ D, IsClub D →
      ∃ z ∈ D, BadAt F.seq z ∧ f z = i ∧
        ¬ (z ∈ PcfProject.StrictLimitPoints (C z) ∧
          typeLT (C z) = (Order.cof (Iio z)).ord) := by
  letI := Cardinal.noMaxOrder (isRegular_succ hm).aleph0_le
  have hu := hm.trans_lt (Order.lt_succ μ)
  have hk := isRegular_succ hm
  obtain ⟨i,hi⟩ := SetIdeal.pressing_down _ (shelah_normal hk hu)
    ((F.badScale_iff_positive hm ha).mp hb) hf
  refine ⟨i,fun C hC D hd => ?_⟩
  have hle : μ.ord < typeLT (Point (Order.succ μ)) := by
    rw [Ordinal.type_toType]
    exact ord_lt_ord.mpr (Order.lt_succ _)
  obtain ⟨t,ht⟩ := Ordinal.typein_surj _ hle
  obtain ⟨b,hb'⟩ := exists_gt t
  have hn := PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  by_contra! hn'
  refine hi ((shelahSmall_iff_system hk hu _).mpr ⟨C,hC,_,
    hd.inter hn (PcfProject.isClub_Ici b),fun z hz he => ?_⟩)
  have hcf : (Order.cof (Iio z)).ord ≤ μ.ord :=
    ord_le_ord.mpr ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small z)))
  refine ⟨hcf.trans_lt ?_,hn' z he.1 hz.1 hz.2⟩
  exact ht.symm.trans_lt ((typein_lt_typein _).mpr (hb'.trans_le he.2))

end InfinitaryCombinatorics.PCF
