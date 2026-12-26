import InfinitaryCombinatorics.PCF.ApproachRegular

/-!
# The two approachability conventions

Shelah, Sh:420, Definition 1.1 uses a small family of subsets at each
level and permits a cofinal set of any order type below the point.
The single-list convention in the library uses minimal order type on a
club. The regular-point side condition in the former must be retained
when comparing them at an arbitrary regular uncountable cardinal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {κ χ : Cardinal.{u}}

/-- Each level contains fewer than κ subsets, all of its own segment. -/
def SmallLevels (P : Point κ → Set (Set (Point κ))) : Prop :=
  ∀ z, #(P z) < κ ∧ ∀ U ∈ P z, U ⊆ Iio z

/-- A cofinal set of order type strictly below z whose initial segments
all belong to earlier levels. -/
def ShortApproach (P : Point κ → Set (Set (Point κ))) (z : Point κ) : Prop :=
  ∃ S : Set (Point κ), S ⊆ Iio z ∧ z ∈ StrictLimitPoints S ∧
    typeLT S < typeLT (Iio z) ∧ ∀ y < z, ∃ t < z, S ∩ Iio y ∈ P t

/-- The family-of-levels formulation of I[κ], Sh:420, Definition 1.1,
including the nonstationarity of the regular points and the demand
at every singular limit in the set, not only on a club. -/
def ShelahSmall (S : Set (Point κ)) : Prop :=
  PcfProject.Nonstationary {z | z ∈ S ∧ (Order.cof (Iio z)).ord = typeLT (Iio z)} ∧
  ∃ P, SmallLevels P ∧ ∀ z ∈ S, Order.IsSuccLimit z →
    (Order.cof (Iio z)).ord < typeLT (Iio z) → ShortApproach P z

/-- Every limit has a cofinal sequence of minimal order type. -/
theorem limit_row {X : Type u} [LinearOrder X] [WellFoundedLT X] {z : X}
    (hz : Order.IsSuccLimit z) :
    ∃ S : Set X, S ⊆ Iio z ∧ z ∈ StrictLimitPoints S ∧
      typeLT S = (Order.cof (Iio z)).ord := by
  obtain ⟨S,hs,ho⟩ := Ordinal.exists_ord_cof_eq (Iio z)
  let f : S → X := fun x => x.val.val
  have hf : StrictMono f := fun _ _ h => h
  refine ⟨range f,forall_mem_range.mpr (fun i => i.val.property),
    ⟨not_isMin_iff.mp hz.not_isMin,fun x hx => ?_⟩,
    (hf.orderIso f).toRelIsoLT.ordinalType_congr.symm.trans ho⟩
  obtain ⟨y,hxy,hy⟩ := hz.lt_iff_exists_lt.mp hx
  obtain ⟨t,ht,hle⟩ := hs ⟨y,hy⟩
  exact ⟨_,mem_range_self (⟨t,ht⟩ : S),hxy.trans_le hle,t.property⟩

/-- Observation 1.2: fill the gaps of a club without increasing any
level to size κ. A whole gap is handled using just the next club point. -/
theorem SmallLevels.fill (hk : κ.IsRegular) {P : Point κ → Set (Set (Point κ))}
    (hp : SmallLevels P) {D : Set (Point κ)} (hd : IsClub D) :
    ∃ Q, SmallLevels Q ∧ ∀ z, Order.IsSuccLimit z →
      (Order.cof (Iio z)).ord < typeLT (Iio z) →
      (z ∈ D → ShortApproach P z) → ShortApproach Q z := by
  classical
  letI := Cardinal.noMaxOrder hk.aleph0_le
  have row (z : Point κ) : ∃ S : Set (Point κ), Order.IsSuccLimit z →
      S ⊆ Iio z ∧ z ∈ StrictLimitPoints S ∧ typeLT S = (Order.cof (Iio z)).ord := by
    by_cases h : Order.IsSuccLimit z
    · obtain ⟨S,hs⟩ := limit_row h
      exact ⟨S,fun _ => hs⟩
    exact ⟨∅,fun hz => (h hz).elim⟩
  choose C hC using row
  have step (y : Point κ) : ∃ t ∈ D, y < t := by
    obtain ⟨v,hv⟩ := exists_gt y
    obtain ⟨t,ht,h⟩ := hd.isCofinal v
    exact ⟨t,ht,hv.trans_le h⟩
  choose next hn hl using step
  let R (t) := range (fun j : Iio (next t) × Iic t => C j.1.val ∩ Iio j.2.val)
  let Q t := P t ∪ R t
  refine ⟨Q,fun t => ⟨?_,?_⟩,fun z hz hlt h => ?_⟩
  · refine (mk_union_le _ _).trans_lt (add_lt_of_lt hk.aleph0_le (hp t).1
      (mk_range_le.trans_lt ?_))
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hk.aleph0_le (initial_small _) ((mk_le_mk_of_subset
      (show Iic t ⊆ Iio (next t) from fun _ he => lt_of_le_of_lt he (hl t))).trans_lt
        (initial_small _))
  · rintro U (h|⟨j,rfl⟩)
    · exact (hp t).2 _ h
    exact fun _ h => (mem_Iio.mp h.2).trans_le j.2.property
  by_cases he : z ∈ D
  · obtain ⟨S,hs,hc,ho,hp'⟩ := h he
    refine ⟨S,hs,hc,ho,fun x hx => ?_⟩
    obtain ⟨t,ht,hm⟩ := hp' x hx
    exact ⟨t,ht,Or.inl hm⟩
  have hgap : ∃ b < z, ∀ y ∈ D, b < y → z ≤ y := by
    by_contra! hg
    apply he
    exact strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
      ⟨not_isMin_iff.mp hz.not_isMin,hg⟩
  obtain ⟨b,hb,hg⟩ := hgap
  obtain ⟨hs,hc,ho⟩ := hC z hz
  refine ⟨C z,hs,hc,ho.trans_lt hlt,fun x hx => ?_⟩
  let t := max b x
  have hle := hg _ (hn t) ((le_max_left _ _).trans_lt (hl t))
  have hne : z ≠ next t := fun h => he (h ▸ hn t)
  exact ⟨t,max_lt hb hx,Or.inr ⟨(⟨z,hle.lt_of_ne hne⟩,⟨x,mem_Iic.mpr (le_max_right b x)⟩),rfl⟩⟩

/-- Compress the levels and an extra earlier parameter into one bounded
list. The parameter permits position-based thinning on the original row. -/
theorem SmallLevels.pack (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {P : Point κ → Set (Set (Point κ))} (hp : SmallLevels P)
    (F : Point κ → Set (Point κ) → Set (Point κ)) (hf : ∀ i U, F i U ⊆ U) :
    ∃ A : Point κ → Set (Point κ), (∀ i, BddAbove (A i)) ∧
      ∃ D, IsClub D ∧ ∀ z ∈ D, ∀ t < z, ∀ i < z, ∀ U ∈ P t, ∃ y < z, A y = F i U := by
  classical
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  have he : #(Point κ × Point κ × Point κ) = #(Point κ) := by
    simp only [mk_prod,Cardinal.lift_id,Point,mk_ord_toType,mul_eq_self hk.aleph0_le]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  have h (t) : Nonempty (P t ↪ Point κ) := (hp t).1.le.trans (mk_ord_toType _).ge
  let g t := (h t).some
  let H (t i : Point κ) := Function.extend (g t) (fun U => F i U.val) (fun _ => ∅)
  let A (x) := H (e.symm x).1 (e.symm x).2.1 (e.symm x).2.2
  have hb (t i y) : BddAbove (H t i y) := by
    by_cases hy : ∃ U, g t U = y
    · obtain ⟨U,rfl⟩ := hy
      rw [show H t i (g t U) = F i U.val from (g t).injective.extend_apply _ _ _]
      exact ⟨t,fun x hx => (mem_Iio.mp ((hp t).2 _ U.property (hf i _ hx))).le⟩
    exact ⟨t,by simp [H,hy]⟩
  choose b hbound using fun t i => strict_bound hk (hp t).1 (fun U => e (t,i,g t U))
  have diag := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hk)
  have hd := diag (fun t => DiagonalInter fun i => Ici (b t i))
    (fun _ => diag _ (fun _ => PcfProject.isClub_Ici _))
  refine ⟨A,fun _ => hb _ _ _,_,hd,fun z hz t ht i hi U hU => ?_⟩
  let u : P t := ⟨U,hU⟩
  refine ⟨_,(hbound t i u).trans_le (hz t ht i hi),?_⟩
  simp only [A,e.symm_apply_apply]
  exact (g t).injective.extend_apply _ _ u

/-- The original shorter-than-z condition can be improved to minimal
order type on a club, uniformly in all the possible input rows. -/
theorem SmallLevels.single (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {P : Point κ → Set (Set (Point κ))} (hp : SmallLevels P) :
    ∃ A : Point κ → Set (Point κ), (∀ i, BddAbove (A i)) ∧
      ∃ D, IsClub D ∧ ∀ z ∈ D, ShortApproach P z → Approachable A z := by
  choose E he ho using fun t : Point κ => Ordinal.exists_ord_cof_eq (Iio t)
  obtain ⟨A,hA,D,hd,h⟩ := hp.pack hk hu (fun i S => rowTrace S (E i))
    (fun _ _ _ hx => hx.1)
  refine ⟨A,hA,D,hd,fun z hz hs => ?_⟩
  obtain ⟨S,hS,hl,ht,hs⟩ := hs
  have hlt : typeLT S < typeLT (Point κ) := ht.trans_le (Ordinal.type_set_le _)
  obtain ⟨i,hi⟩ := Ordinal.typein_surj _ hlt
  have hi' : i < z := (typein_lt_typein _).mp (hi.trans_lt ht)
  let e : S ≃o Iio i := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp hi.symm).some
  have hc (x) (hx : x < z) : ∃ y ∈ S, x ≤ y := by
    obtain ⟨y,hy,hxy,_⟩ := hl.2 x hx
    exact ⟨y,hy,hxy.le⟩
  have hco : ℵ₀ ≤ Order.cof (Iio z) := by
    obtain ⟨x,hx⟩ := hl.1
    letI : Nonempty (Iio z) := ⟨⟨x,hx⟩⟩
    letI : NoMaxOrder (Iio z) := ⟨fun y => by
      obtain ⟨v,_,hyv,hv⟩ := hl.2 _ y.property
      exact ⟨⟨v,hv⟩,hyv⟩⟩
    exact Order.aleph0_le_cof
  obtain ⟨hc',ho'⟩ := rowTrace_cofinal e hS hc hco (he i) (ho i)
  refine ⟨_,?_,hc',ho',fun y hy => ?_⟩
  · exact fun _ hx => hS hx.1
  obtain ⟨t,ht',hmem⟩ := hs y hy
  rw [← rowTrace_cut]
  exact h z hz t ht' i hi' _ hmem

/-- Exact comparison. A single bounded list suffices at the singular
limits. The restriction on regular points is kept separate. -/
theorem shelahSmall_iff (hk : κ.IsRegular) (hu : ℵ₀ < κ) (S : Set (Point κ)) :
    ShelahSmall S ↔ ApproachabilitySmall S ∧
      PcfProject.Nonstationary {z | z ∈ S ∧ (Order.cof (Iio z)).ord = typeLT (Iio z)} := by
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  constructor
  · rintro ⟨hs,P,hP,h⟩
    refine ⟨?_,hs⟩
    obtain ⟨E,he,ha⟩ := hs
    obtain ⟨A,hA,D,hd,h'⟩ := hP.single hk hu
    have hl := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point κ)) from
      fun s => ⟨s,mem_univ _,le_rfl⟩)
    refine ⟨A,hA,_,(hd.inter hn he).inter hn hl,fun z hz hS =>
      h' z hz.1.1 (h z hS (isSuccLimit_of_mem_strictLimitPoints_univ hz.2) ?_)⟩
    have hle : (Order.cof (Iio z)).ord ≤ typeLT (Iio z) := by
      rw [Cardinal.ord_le,Ordinal.card_type]
      exact Order.cof_le_cardinalMk _
    exact hle.lt_of_ne fun eq => ha z hz.1.2 ⟨hS,eq⟩
  rintro ⟨⟨A,_,D,hd,ha⟩,hs⟩
  let P (y : Point κ) := range (fun t : Iic y => A t.val ∩ Iio y)
  have hp : SmallLevels P := by
    refine fun y => ⟨mk_range_le.trans_lt ?_,?_⟩
    · obtain ⟨t,hy⟩ := exists_gt y
      exact (mk_le_mk_of_subset (show Iic y ⊆ Iio t from
        fun _ h => lt_of_le_of_lt h hy)).trans_lt (initial_small t)
    · rintro _ ⟨t,rfl⟩ _ h
      exact h.2
  obtain ⟨Q,hQ,h⟩ := hp.fill hk hd
  refine ⟨hs,Q,hQ,fun z hz hl ht => h z hl ht (fun hD => ?_)⟩
  obtain ⟨c,hc,hlim,ho,hr⟩ := ha z hD hz
  refine ⟨c,hc,hlim,ho.trans_lt ht,fun y hy => ?_⟩
  obtain ⟨t,ht',heq⟩ := hr y hy
  refine ⟨max y t,max_lt hy ht',⟨⟨t,mem_Iic.mpr (le_max_right _ _)⟩,?_⟩⟩
  dsimp only
  rw [heq]
  exact inter_eq_self_of_subset_left (fun _ h => (mem_Iio.mp h.2).trans_le (le_max_left _ _))

/-- Sh:420, Conclusion 1.7 in its original levels convention. At fixed
cofinality χ, any regular point lies below a bounded cut. -/
theorem stationary_shelahSmall (hc : χ.IsRegular) (hk : κ.IsRegular)
    (hl : Order.succ χ < κ) :
    ∃ S : Set (Point κ), InfinitaryCombinatorics.Stationary S ∧ ShelahSmall S ∧
      ∀ z ∈ S, Order.cof (Iio z) = χ := by
  obtain ⟨S,hS,ha,h⟩ := stationary_subset_approachability hc hk hl
  have he := (Order.lt_succ χ).trans hl
  refine ⟨S,hS,(shelahSmall_iff hk (hc.aleph0_le.trans_lt he) S).mpr ⟨ha,?_⟩,h⟩
  have hlt : χ.ord < typeLT (Point κ) := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr he
  obtain ⟨y,hy⟩ := Ordinal.typein_surj _ hlt
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨t,ht⟩ := exists_gt y
  refine ⟨Ici t,PcfProject.isClub_Ici _,fun z hz hq => ?_⟩
  have heq : typein (α := Point κ) (· < ·) z = χ.ord :=
    hq.2.symm.trans (congrArg Cardinal.ord (h z hq.1))
  exact (ht.trans_le hz).ne (typein_injective (α := Point κ) (· < ·) (hy.trans heq.symm))

/-- At an infinite cardinal's successor the extra condition is automatic:
the regular points lie at or below the initial ordinal of the predecessor. -/
theorem shelahSmall_succ_iff {μ : Cardinal.{u}} (hm : ℵ₀ ≤ μ)
    (S : Set (Point (Order.succ μ))) : ShelahSmall S ↔ ApproachabilitySmall S := by
  have hr := isRegular_succ hm
  rw [shelahSmall_iff hr (hm.trans_lt (Order.lt_succ _))]
  refine and_iff_left_of_imp (fun _ => ?_)
  have hlt : μ.ord < typeLT (Point (Order.succ μ)) := by
    rw [Ordinal.type_toType]
    exact Cardinal.ord_lt_ord.mpr (Order.lt_succ _)
  obtain ⟨y,hy⟩ := Ordinal.typein_surj _ hlt
  letI := Cardinal.noMaxOrder hr.aleph0_le
  obtain ⟨t,ht⟩ := exists_gt y
  refine ⟨Ici t,PcfProject.isClub_Ici _,fun z hz hq => ?_⟩
  have heq : typein (α := Point (Order.succ μ)) (· < ·) z ≤ μ.ord :=
    hq.2.ge.trans (Cardinal.ord_le_ord.mpr
      ((Order.cof_le_cardinalMk _).trans (Order.lt_succ_iff.mp (initial_small z))))
  exact ((typein_lt_typein _).mpr (ht.trans_le hz)).not_ge (heq.trans_eq hy.symm)

end InfinitaryCombinatorics.PCF
