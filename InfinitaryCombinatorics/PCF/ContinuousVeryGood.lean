import InfinitaryCombinatorics.PCF.LocalExact
import InfinitaryCombinatorics.PCF.NarrowSquare

/-!
# Continuous very good scales

Cummings, Foreman and Magidor, *Squares, scales and stationary reflection*,
Definition 3.16 and Theorem 6. Lower a coordinate only when a club
already witnesses strict growth bounded by the old value there.
Uniqueness of these column suprema makes the lowering compatible even
at nested limit points. The resulting scale keeps the same factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set

universe u
variable {I X : Type u} [LinearOrder X] {a : I → Cardinal.{u}}
  {f g : X → Section a} {δ : X} {j : I} {C D : Set (Iio δ)}

structure ClubColumn (f : X → Section a) (δ : X) (j : I) (C : Set (Iio δ)) : Prop where
  club : IsClub C
  increasing : ∀ x ∈ C, ∀ y ∈ C, x < y → f x.val j < f y.val j
  below : ∀ x ∈ C, f x.val j < f δ j

noncomputable def columnSup (f : X → Section a) (δ : X) (j : I) (C : Set (Iio δ)) :=
  ⨆ x : C, ordinalRows f x.val.val j

theorem ClubColumn.le (h : ClubColumn f δ j C) : columnSup f δ j C ≤ ordinalRows f δ j :=
  Ordinal.iSup_le fun x => (ordinalRows_lt_iff.mpr (h.below _ x.property)).le

/-- The new rows are pointwise below the old ones, unchanged at low
cofinalities and tight at every sufficiently coherent column. -/
structure Tightens (f g : X → Section a) : Prop where
  le : ∀ x i, g x i ≤ f x i
  low : ∀ x, Order.cof (Iio x) ≤ #I → g x = f x
  eq : ∀ x, #I < Order.cof (Iio x) → ∀ i C, ClubColumn f x i C →
    ordinalRows g x i = columnSup f x i C

section
variable [WellFoundedLT X]

theorem ClubColumn.unique (h : ClubColumn f δ j C) (h' : ClubColumn f δ j D)
    (hδ : ℵ₀ < Order.cof (Iio δ)) : columnSup f δ j C = columnSup f δ j D := by
  have le {S T : Set (Iio δ)} (hS : ClubColumn f δ j S) (hT : ClubColumn f δ j T) :
      columnSup f δ j S ≤ columnSup f δ j T := by
    apply Ordinal.iSup_le
    intro x
    obtain ⟨y,⟨hy,hyt⟩,hxy⟩ := (hS.club.inter hδ.ne' hT.club).isCofinal x.val
    apply le_trans _ (Ordinal.le_iSup (fun z : T => ordinalRows f z.val.val j) ⟨y,hyt⟩)
    rcases hxy.eq_or_lt with rfl|hlt
    · exact le_rfl
    exact (ordinalRows_lt_iff.mpr (hS.increasing _ x.property _ hy hlt)).le
  exact le_antisymm (le h h') (le h' h)

/-- No choice of a fixed club or a coherent club sequence is needed. -/
theorem exists_tightening (f : X → Section a) (hl : ℵ₀ ≤ #I) : ∃ g, Tightens f g := by
  classical
  have step (x : X) (i : I) : ∃ p : Point (a i), p ≤ f x i ∧
      (Order.cof (Iio x) ≤ #I → p = f x i) ∧
      (#I < Order.cof (Iio x) → ∀ C, ClubColumn f x i C →
        (Ordinal.ToType.mk.symm p).val = columnSup f x i C) := by
    by_cases he : #I < Order.cof (Iio x) ∧ ∃ C, ClubColumn f x i C
    · obtain ⟨hx,C,hc⟩ := he
      have hb : columnSup f x i C < (a i).ord :=
        hc.le.trans_lt (Ordinal.ToType.mk.symm (f x i)).property
      refine ⟨Ordinal.ToType.mk ⟨_,hb⟩,?_,fun h => (hx.not_ge h).elim,fun _ D hd => ?_⟩
      · apply Ordinal.ToType.mk.symm.le_iff_le.mp
        rw [OrderIso.symm_apply_apply]
        exact hc.le
      rw [OrderIso.symm_apply_apply]
      exact hc.unique hd (hl.trans_lt hx)
    exact ⟨_,le_rfl,fun _ => rfl,fun hx C hc => (he ⟨hx,C,hc⟩).elim⟩
  choose g hg using step
  exact ⟨g,fun x i => (hg x i).1,fun x hx => funext fun i => (hg x i).2.1 hx,
    fun x hx i => (hg x i).2.2 hx⟩

end

/-- Restrict a club to one of its true limit points, keeping the
original indices (not an arbitrary enumeration of the smaller club). -/
theorem club_trace {y : Iio δ} (hc : IsClub C) (hy : y ∈ PcfProject.StrictLimitPoints C) :
    IsClub {x : Iio y.val | (⟨x.val,lt_trans x.property y.property⟩ : Iio δ) ∈ C} := by
  let e (x : Iio y.val) : Iio δ := ⟨x.val,lt_trans x.property y.property⟩
  have hm : StrictMono e := fun _ _ h => h
  constructor
  · intro S hS hn _ z hl
    change e z ∈ C
    have hsub : e '' S ⊆ C := image_subset_iff.mpr hS
    have hd : DirectedOn (· ≤ ·) (e '' S) := by
      intro p hp q hq
      rcases le_total p q with h|h
      · exact ⟨q,hq,h,le_rfl⟩
      exact ⟨p,hp,le_rfl,h⟩
    refine hc.dirSupClosed hsub (hn.image _) hd ?_
    · constructor
      · rintro _ ⟨x,hx,rfl⟩
        exact hm.monotone (hl.1 hx)
      intro b hb
      by_contra! h
      let t : Iio y.val := ⟨b.val,lt_trans (show b.val < z.val from h) z.property⟩
      exact (show t < z from h).not_ge (hl.2 (show t ∈ upperBounds S from
        fun x hx => hb (mem_image_of_mem e hx)))
  intro x
  obtain ⟨u,hu,h₁,h₂⟩ := hy.2 (e x) x.property
  exact ⟨⟨u.val,h₂⟩,hu,h₁.le⟩

theorem ClubColumn.trace (h : ClubColumn f δ j C)
    {y : Iio δ} (hy : y ∈ PcfProject.StrictLimitPoints C) :
    ClubColumn f y.val j {x : Iio y.val |
      (⟨x.val,lt_trans x.property y.property⟩ : Iio δ) ∈ C} :=
  ⟨club_trace h.club hy,fun _ hx _ hz hlt => h.increasing _ hx _ hz hlt,
    fun x hx => h.increasing _ hx y
      (PcfProject.strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed hy)
        x.property⟩

theorem Tightens.above (hg : Tightens f g) (hi : ℵ₀ ≤ #I)
    (hδ : #I < Order.cof (Iio δ)) (h : ClubColumn f δ j C) (x : Iio δ) (hx : x ∈ C) :
    f x.val j < g δ j := by
  obtain ⟨_,hn⟩ := initial_limit (one_lt_aleph0.trans (hi.trans_lt hδ))
  letI := hn
  obtain ⟨b,hb⟩ := exists_gt x
  obtain ⟨y,hy,hby⟩ := h.club.isCofinal b
  have hr : ordinalRows f x.val j < ordinalRows g δ j := by
    rw [hg.eq _ hδ j C h]
    exact (ordinalRows_lt_iff.mpr (h.increasing _ hx _ hy (hb.trans_le hby))).trans_le
      (Ordinal.le_iSup (fun z : C => ordinalRows f z.val.val j) ⟨y,hy⟩)
  exact Ordinal.ToType.mk.symm.lt_iff_lt.mp hr

theorem Tightens.above_acc (hg : Tightens f g) (hi : ℵ₀ ≤ #I) (h : ClubColumn f δ j C)
    {y : Iio δ} (hy : y ∈ PcfProject.StrictLimitPoints C)
    {x : Iio δ} (hx : x ∈ C) (hxy : x < y) : f x.val j < g y.val j := by
  rcases le_or_gt (Order.cof (Iio y.val)) #I with hl|hl
  · rw [hg.low _ hl]
    exact h.increasing x hx y
      (PcfProject.strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed hy) hxy
  exact hg.above hi hl (h.trace hy) ⟨x.val,hxy⟩ hx

variable [LinearOrder I]

/-- The old endpoint bounds the entire increasing club at all
sufficiently late coordinates. Pairwise tail bounds alone are not
uniform; a cofinal fiber of cutoffs suffices. -/
theorem VeryGoodAt.club_columns (h : VeryGoodAt f δ)
    (hf : Increasing f) (hd : #I < Order.cof (Iio δ)) :
    ∃ C, IsClub C ∧ ∃ i, ∀ j ≥ i, ClubColumn f δ j C := by
  obtain ⟨C,hC,k,hk⟩ := h
  let A (i : I) := {x : Iio δ | x ∈ C ∧ ∀ j ≥ i, f x.val j < f δ j}
  have hu : IsCofinal (⋃ i, A i) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := hC.isCofinal x
    obtain ⟨i,hi⟩ := hf y.property
    exact ⟨y,mem_iUnion.mpr ⟨i,hy,hi⟩,hxy⟩
  obtain ⟨i,hi⟩ := isCofinal_of_isCofinal_iUnion hu hd
  refine ⟨C,hC,max k i,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  refine ⟨hC,fun x hx y hy hxy => hk x hx y hy hxy j h₁,fun x hx => ?_⟩
  obtain ⟨y,⟨hy,ht⟩,hxy⟩ := hi x
  rcases hxy.eq_or_lt with rfl|hlt
  · exact ht j h₂
  exact (hk x hx y hy hlt j h₁).trans (ht j h₂)

theorem Tightens.veryGoodAt [WellFoundedLT X] (hg : Tightens f g) (hi : ℵ₀ ≤ #I)
    (hf : Increasing f) (hd : #I < Order.cof (Iio δ)) (h : VeryGoodAt f δ) :
    VeryGoodAt g δ := by
  obtain ⟨hne,hnm⟩ := initial_limit (one_lt_aleph0.trans (hi.trans_lt hd))
  letI := hne
  letI := hnm
  obtain ⟨C,hC,k,hk⟩ := h.club_columns hf hd
  refine ⟨_,PcfProject.strictLimitPoints_isClub (hi.trans_lt hd).ne' hC.isCofinal,
    k,fun x hx y hy hxy j hj => ?_⟩
  exact (hg.le _ j).trans_lt (hg.above_acc hi (hk j hj) hy
    (PcfProject.strictLimitPoints_subset_of_dirSupClosed hC.dirSupClosed hx) hxy)

/-- Every new row still eventually dominates every earlier *old* row. -/
theorem Tightens.reaches (hg : Tightens f g) (hi : ℵ₀ ≤ #I) (hf : Increasing f)
    (hv : EverywhereVeryGood f) {x y} (h : x < y) : TailLT (f x) (g y) := by
  rcases le_or_gt (Order.cof (Iio y)) #I with hl|hl
  · rw [hg.low _ hl]
    exact hf h
  obtain ⟨C,hC,k,hk⟩ := (hv y hl).club_columns hf hl
  obtain ⟨_,hnm⟩ := initial_limit (one_lt_aleph0.trans (hi.trans_lt hl))
  letI := hnm
  obtain ⟨b,hb⟩ := exists_gt (⟨x,h⟩ : Iio y)
  obtain ⟨z,hz,hbz⟩ := hC.isCofinal b
  obtain ⟨i,hi'⟩ := hf (show x < z.val from hb.trans_le hbz)
  refine ⟨max k i,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  exact (hi' j h₂).trans (hg.above hi hl (hk j h₁) _ hz)

theorem Tightens.increasing (hg : Tightens f g) (hi : ℵ₀ ≤ #I) (hf : Increasing f)
    (hv : EverywhereVeryGood f) : Increasing g := by
  intro x y h
  obtain ⟨i,hx⟩ := hg.reaches hi hf hv h
  exact ⟨i,fun j hj => (hg.le _ _).trans_lt (hx j hj)⟩

/-- Exactness in the scale sense compares to *arbitrary* ordinal-valued
tests, not only tests known in advance to be in the original product. -/
def ExactAt (f : X → Section a) (δ : X) : Prop :=
  OrdinalProduct.ExactUpper (SetIdeal.ofFilter Filter.atTop)
    (ordinalRows (fun x : Iio δ => f x.val)) (ordinalRows f δ)

/-- A strictly increasing club on a common tail reaches a single row
above a given test below the column suprema. -/
theorem club_sup_test (hd : #I < Order.cof (Iio δ)) (hi : ℵ₀ ≤ #I)
    (hC : IsClub C) {k : I} (hk : ∀ j ≥ k, ClubColumn f δ j C)
    (u : I → Ordinal.{u}) (hu : ∀ j ≥ k, u j < columnSup f δ j C) :
    ∃ x ∈ C, ∀ j ≥ k, u j < ordinalRows f x.val j := by
  classical
  obtain ⟨hne,hnm⟩ := initial_limit (one_lt_aleph0.trans (hi.trans_lt hd))
  letI := hne
  letI := hnm
  have step (j : I) : ∃ x : Iio δ, k ≤ j → x ∈ C ∧ u j < ordinalRows f x.val j := by
    by_cases h : k ≤ j
    · obtain ⟨x,hx⟩ := Ordinal.lt_iSup_iff.mp (hu j h)
      exact ⟨x.val,fun _ => ⟨x.property,hx⟩⟩
    exact ⟨Classical.arbitrary _,fun h' => (h h').elim⟩
  choose z hz using step
  obtain ⟨y,hy⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range z) from
    fun h => hd.not_ge ((Order.cof_le h).trans mk_range_le))
  obtain ⟨x,hx,hyx⟩ := hC.isCofinal y
  refine ⟨x,hx,fun j hj => ?_⟩
  obtain ⟨hm,ht⟩ := hz j hj
  exact ht.trans (ordinalRows_lt_iff.mpr ((hk j hj).increasing _ hm _ hx
    ((hy _ (mem_range_self _)).trans_le hyx)))

theorem Tightens.exactAt (hg : Tightens f g) (hi : ℵ₀ ≤ #I) (hf : Increasing f)
    (hv : EverywhereVeryGood f) (hd : #I < Order.cof (Iio δ)) : ExactAt g δ := by
  letI : Nonempty I := mk_ne_zero_iff.mp (aleph0_pos.trans_le hi).ne'
  constructor
  · intro x
    obtain ⟨i,hi'⟩ := hg.increasing hi hf hv x.property
    exact tail_eventually_iff.mpr ⟨i,fun j hj => ordinalRows_lt_iff.mpr (hi' j hj)⟩
  intro t ht
  obtain ⟨l,hl⟩ := tail_eventually_iff.mp ht
  obtain ⟨C,hC,k,hk⟩ := (hv δ hd).club_columns hf hd
  let m := max k l
  have hm (j) (hj : m ≤ j) := hk j ((le_max_left _ _).trans hj)
  have hu (j) (hj : m ≤ j) : t j < columnSup f δ j C := by
    rw [← hg.eq _ hd _ _ (hm j hj)]
    exact hl _ ((le_max_right _ _).trans hj)
  obtain ⟨x,_,hx⟩ := club_sup_test hd hi hC hm t hu
  obtain ⟨_,hnm⟩ := initial_limit (one_lt_aleph0.trans (hi.trans_lt hd))
  letI := hnm
  obtain ⟨y,hy⟩ := exists_gt x
  obtain ⟨i,hi'⟩ := hg.reaches hi hf hv (show x.val < y.val from hy)
  refine ⟨y,tail_eventually_iff.mpr ⟨max m i,fun j hj => ?_⟩⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  exact (hx j h₁).trans (Ordinal.ToType.mk.symm.strictMono (hi' j h₂))

/-- CFM Definition 3.16. Exactness of the endpoint is conditional on
existence of an exact upper bound for the original initial segment. -/
def ScaleContinuousAt (f : X → Section a) (δ : X) : Prop :=
  (∃ g, OrdinalProduct.ExactUpper (SetIdeal.ofFilter Filter.atTop)
    (ordinalRows (fun x : Iio δ => f x.val)) g) → ExactAt f δ

/-- The new row is an exact upper bound. At a high point all other exact
upper bounds for this initial segment agree with it on an order tail. -/
theorem ExactAt.unique (he : ExactAt f δ) (hd : ℵ₀ < Order.cof (Iio δ))
    [Nonempty I] {p : I → Ordinal.{u}}
    (hp : OrdinalProduct.ExactUpper (SetIdeal.ofFilter Filter.atTop)
      (ordinalRows (fun x : Iio δ => f x.val)) p) :
    ∃ i, ∀ j ≥ i, ordinalRows f δ j = p j := by
  letI := (initial_limit (one_lt_aleph0.trans hd)).1
  exact tail_eventually_iff.mp (OrdinalProduct.ExactUpper.unique he hp)

variable [WellFoundedLT X]

/-- CFM Theorem 6, on the original factors and with pointwise lowering.
The endpoint is exact at each high point, not just continuous. -/
theorem TailScale.tighten [NoMaxOrder X] (F : TailScale a X)
    (hi : ℵ₀ ≤ #I) (hv : EverywhereVeryGood F.seq) :
    ∃ G : TailScale a X, Tightens F.seq G.seq ∧ EverywhereVeryGood G.seq ∧
      ∀ δ, #I < Order.cof (Iio δ) → ExactAt G.seq δ := by
  obtain ⟨g,hg⟩ := exists_tightening F.seq hi
  have co (t : Section a) : ∃ y, TailLT t (g y) := by
    obtain ⟨x,hx⟩ := F.cofinal t
    obtain ⟨y,hy⟩ := exists_gt x
    exact ⟨y,hx.trans (hg.reaches hi F.increasing hv hy)⟩
  exact ⟨⟨g,hg.increasing hi F.increasing hv,co⟩,hg,
    fun δ hd => hg.veryGoodAt hi F.increasing hd (hv δ hd),
    fun _ hd => hg.exactAt hi F.increasing hv hd⟩

theorem TailScale.continuous_veryGood [NoMaxOrder X] (F : TailScale a X)
    (hi : ℵ₀ ≤ #I) (hv : EverywhereVeryGood F.seq) :
    ∃ G : TailScale a X, EverywhereVeryGood G.seq ∧
      ∀ δ, #I < Order.cof (Iio δ) → ScaleContinuousAt G.seq δ := by
  obtain ⟨G,_,hg,he⟩ := F.tighten hi hv
  exact ⟨G,hg,fun δ hd _ => he δ hd⟩

/-- Theorems 4 and 6, including the initial choice of factors. -/
theorem singular_tight_of_square {κ μ : Cardinal.{u}} (hk : κ.IsSingular)
    (hm : μ < κ) (hs : SquareAtMost κ μ) :
    ∃ b : Point κ.ord.cof → Cardinal.{u}, StrictMono b ∧ Factors b κ ∧
      ∃ F : TailScale b (Point (Order.succ κ)), EverywhereVeryGood F.seq ∧
        ∀ δ, κ.ord.cof < Order.cof (Iio δ) → ExactAt F.seq δ := by
  obtain ⟨b,hb,ha,F,hv⟩ := singular_everywhereVeryGood_of_square hk hm hs
  letI := Cardinal.noMaxOrder (isRegular_succ hk.aleph0_le).aleph0_le
  obtain ⟨G,_,hg,he⟩ := F.tighten (ha.large_index hk.aleph0_le) hv
  exact ⟨b,hb,ha,G,hg,fun δ hd => he δ ((mk_ord_toType _).trans_lt hd)⟩

/-- A check on the output of tightening: cofinality is the cofinality
of the point, on an actual order tail. An arbitrary small coordinate
cannot be required to have this cofinality. -/
theorem ExactAt.tail_cof [Nonempty I] (he : ExactAt f δ) (hf : Increasing f)
    (hl : ℵ₀ ≤ #I) (hd : #I < Order.cof (Iio δ)) (h : GoodAt f δ) :
    ∃ i, ∀ j ≥ i, (ordinalRows f δ j).cof = Order.cof (Iio δ) := by
  obtain ⟨hn,hx⟩ := initial_limit (one_lt_aleph0.trans (hl.trans_lt hd))
  letI := hn
  letI := hx
  obtain ⟨p,hp,hc⟩ := (good_iff_uniform_exact (F := fun x : Iio δ => f x.val)
    (fun {_ _} h => hf h) hd).mp h
  obtain ⟨i,hi⟩ := he.unique (hl.trans_lt hd) hp
  exact ⟨i,fun j hj => by rw [hi j hj,hc]⟩

end InfinitaryCombinatorics.PCF
