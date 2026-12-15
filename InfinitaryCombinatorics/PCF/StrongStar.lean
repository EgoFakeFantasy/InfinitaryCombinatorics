import InfinitaryCombinatorics.PCF.StationaryExact

/-!
# Strong increase, uniform exact bounds and the star property

Abraham–Magidor, *Cardinal Arithmetic*, Definitions 2.4 and 2.8,
Exercises 2.5 and 2.6, Lemma 2.7 and Theorem 2.15.
All comparisons concern the original ideal on ordinal functions.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Cardinal Set PcfProject
universe u
variable {I X : Type u} [LinearOrder X] {J : Ideal I} {θ : Cardinal.{u}}
  {f d : X → I → Ordinal.{u}}

/-- Each row has its own exceptional set, paid once for all pairs. -/
def StronglyIncreasing (J : Ideal I) (f : X → I → Ordinal.{u}) : Prop :=
  ∃ Z : X → I → Prop, (∀ x, J.Small (· ∈ (Z x))) ∧
    ∀ ⦃x y⦄, x < y → ∀ i, ¬ Z x i → ¬ Z y i → f x i < f y i

/-- Pay only for the later row, not both rows. -/
def FreeEarlier (J : Ideal I) (f : X → I → Ordinal.{u}) : Prop :=
  ∀ y, J.Eventually fun i => ∀ x < y, f x i < f y i

theorem freeEarlier_iff : FreeEarlier J f ↔
    ∀ y, J.Eventually fun i => (⨆ x : Iio y, Order.succ (f x.val i)) ≤ f y i := by
  constructor
  · intro h y
    exact J.eventually_mono (h y) fun _ h' =>
      Ordinal.iSup_le fun x => Order.succ_le_of_lt (h' x x.property)
  intro h y
  exact J.eventually_mono (h y) fun _ h' x hx =>
    (Order.lt_succ _).trans_le ((Ordinal.le_iSup _ (⟨x,hx⟩ : Iio y)).trans h')

theorem FreeEarlier.strong (h : FreeEarlier J f) : StronglyIncreasing J f :=
  ⟨fun y i => ¬ ∀ x < y, f x i < f y i,h,
    fun {x _} hxy _ _ h' => not_not.mp h' x hxy⟩

theorem StronglyIncreasing.increasing (h : StronglyIncreasing J f) : Increasing J f := by
  obtain ⟨Z,hZ,ho⟩ := h
  intro x y hxy
  apply J.subset_small (J.union_small (hZ x) (hZ y))
  intro i hi
  by_cases h : Z x i
  · exact Or.inl h
  exact Or.inr (Classical.byContradiction fun h' => hi (ho hxy i h h'))

/-- Sandwich argument; the upper inequality really can be weak.
The next-index map need only stay below each later index. -/
theorem StronglyIncreasing.sandwich (h : StronglyIncreasing J d)
    (s : X → X) (hs : ∀ ⦃x y⦄, x < y → s x ≤ y)
    (hl : ∀ x, LtMod J (d x) (f x))
    (hu : ∀ x, J.Eventually fun i => f x i ≤ d (s x) i) :
    StronglyIncreasing J f := by
  obtain ⟨Z,hZ,ho⟩ := h
  let W x i := Z x i ∨ Z (s x) i ∨ ¬ d x i < f x i ∨ ¬ f x i ≤ d (s x) i
  refine ⟨W,fun x => J.union_small (hZ x) (J.union_small (hZ _) (J.union_small (hl x) (hu x))),?_⟩
  intro x y hxy i hx hy
  unfold W at hx hy
  push Not at hx hy
  refine hx.2.2.2.trans_lt (lt_of_le_of_lt ?_ hy.2.2.1)
  rcases (hs hxy).eq_or_lt with h'|h'
  · rw [h']
  exact (ho h' _ hx.2.1 hy.1).le

/-- Coordinates omitted by a final segment of rows form a small set. -/
theorem cofinal_columns {Z : X → I → Prop} (hz : ∀ x, J.Small (· ∈ (Z x)))
    (hi : #I < Order.cof X) [Nonempty X] :
    J.Eventually fun i => IsCofinal {x | ¬ Z x i} := by
  classical
  have pick (i) : ∃ a : X, ¬ IsCofinal {x | ¬ Z x i} → ∀ y ≥ a, Z y i := by
    by_cases h : IsCofinal {x | ¬ Z x i}
    · exact ⟨Classical.arbitrary X,fun hn => False.elim (hn h)⟩
    unfold IsCofinal at h
    push Not at h
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun _ y hy => Classical.byContradiction fun h' => hy.not_gt (ha y h')⟩
  choose a ha using pick
  obtain ⟨x,hx⟩ := bound_family hi a
  exact J.subset_small (hz x) fun i h => ha i h x (hx i).le

/-- The supremum on a cofinal column has cofinality exactly that
of the row order. -/
theorem column_cof [NoMaxOrder X] {S : Set X} (hs : IsCofinal S)
    {r : S → Ordinal.{u}} (hr : StrictMono r) :
    (⨆ x, r x).cof = Order.cof X := by
  letI : NoMaxOrder S := ⟨fun x => by
    obtain ⟨y,hy⟩ := exists_gt x.val
    obtain ⟨z,hz,h⟩ := hs y
    exact ⟨⟨z,hz⟩,hy.trans_le h⟩⟩
  have e : StrictMono (fun x : S => x.val) := fun _ _ h => h
  have h : IsCofinal (range (fun x : S => x.val)) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := hs x
    exact ⟨y,⟨⟨y,hy⟩,rfl⟩,hxy⟩
  exact (Ordinal.cof_iSup hr).trans (Order.cof_congr_of_strictMono e h)

/-- The strong subsequence supplies its own exact upper bound.
Take a supremum only over the rows paying for the coordinate. -/
theorem StronglyIncreasing.exact [NoMaxOrder X] [Nonempty X] (h : StronglyIncreasing J f)
    (hi : #I < Order.cof X) :
    ∃ g, ExactUpper J f g ∧ J.Eventually fun i => (g i).cof = Order.cof X := by
  classical
  obtain ⟨Z,hZ,ho⟩ := h
  let S i := {x | ¬ Z x i}
  let g (i : I) := ⨆ x : S i, f x.val i
  have hs : J.Eventually fun i => IsCofinal (S i) := cofinal_columns hZ hi
  refine ⟨g,⟨?_,?_⟩,J.eventually_mono hs fun i h' =>
    column_cof (r := fun x : S i => f x.val i) h' (fun x y h => ho h _ x.property y.property)⟩
  · intro x
    have hh : J.Eventually fun i => ¬ Z x i := J.subset_small (hZ x) fun _ hp => not_not.mp hp
    obtain ⟨y,hy⟩ := exists_gt x
    apply J.eventually_mono (J.eventually_and hs hh)
    rintro i ⟨hsi,hxi⟩
    obtain ⟨z,hz,hyz⟩ := hsi y
    exact (ho (hy.trans_le hyz) i hxi hz).trans_le
      (Ordinal.le_iSup (fun x : S i => f x.val i) ⟨z,hz⟩)
  intro t ht
  have pick (i : I) : ∃ y, t i < g i → y ∈ S i ∧ t i < f y i := by
    by_cases h : t i < g i
    · obtain ⟨x,hx⟩ := Ordinal.lt_iSup_iff.mp (show t i < ⨆ y : S i, f y.val i from h)
      exact ⟨x.val,fun _ => ⟨x.property,hx⟩⟩
    exact ⟨Classical.arbitrary X,fun he => False.elim (h he)⟩
  choose b hb using pick
  obtain ⟨x,hx⟩ := bound_family hi b
  have hh : J.Eventually fun i => ¬ Z x i := J.subset_small (hZ x) fun _ hp => not_not.mp hp
  exact ⟨x,J.eventually_mono (J.eventually_and ht hh) fun i hp =>
    (hb i hp.1).2.trans (ho (hx i) i (hb i hp.1).1 hp.2)⟩

omit [LinearOrder X] in
/-- Upgrade cofinalities on negligible coordinates without changing
the equivalence class of the exact upper bound. -/
theorem ExactUpper.uniformize {g : I → Ordinal.{u}} (he : ExactUpper J f g)
    (ht : θ.IsRegular) (hc : J.Eventually fun i => (g i).cof = θ) :
    ∃ z, ExactUpper J f z ∧ ∀ i, (z i).cof = θ := by
  classical
  let z (i) := if (g i).cof = θ then g i else θ.ord
  refine ⟨z,he.congr (J.eventually_mono hc fun i hi => (if_pos hi).symm),fun i => ?_⟩
  unfold z
  split
  · assumption
  exact ht.cof_ord

/-- The star quantifier ranges over all cofinal sets of indices.
The selected subsequence has order type θ, and need not be cofinal. -/
def Star (J : Ideal I) (f : X → I → Ordinal.{u}) (θ : Cardinal.{u}) : Prop :=
  ∀ D : Set X, IsCofinal D → ∃ e : Point θ → X, StrictMono e ∧ range e ⊆ D ∧
    StronglyIncreasing J (fun t => f (e t))

theorem pointwise_strong (h : ∀ i, StrictMono (fun x => d x i)) :
    StronglyIncreasing J d :=
  ⟨fun _ _ => False,fun _ => J.empty_small,fun {_ _} hxy i _ _ => h i hxy⟩

theorem strong_of_sandwich [WellFoundedLT X] [NoMaxOrder X]
    (h : ∀ i, StrictMono (fun x => d x i)) (hl : ∀ x, LtMod J (d x) (f x))
    (hu : ∀ ⦃x y⦄, x < y → LtMod J (f x) (d y)) :
    StronglyIncreasing J f := by
  have hn (x : X) : (Ioi x).Nonempty := exists_gt x
  let s (x : X) := wellFounded_lt.min (Ioi x) (hn x)
  have hs (x : X) : x < s x := wellFounded_lt.min_mem _ _
  exact (pointwise_strong h).sandwich s (fun {x y} hxy =>
    wellFounded_lt.min_le (show y ∈ Ioi x from hxy)) hl
    (fun x => J.eventually_mono (hu (hs x)) fun _ p => p.le)

theorem Good.star [NoMaxOrder X] (hg : Good J f θ) (hf : Increasing J f)
    (ht : θ.IsRegular) (hx : θ ≤ Order.cof X) : Star J f θ := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  intro D hd
  obtain ⟨d,q,hm,hdD,hq,hqf,hfq⟩ := hg.sandwich hf ht hx hd
  exact ⟨d,hm,hdD,strong_of_sandwich hq hqf hfq⟩

theorem Star.projects [WellFoundedLT X] (h : Star J f θ) (hf : Increasing J f)
    (ht : θ.IsRegular) (hi : #I < θ) : Projects J f θ := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  letI := point_nonempty ht
  intro S hS hT
  by_contra hn
  unfold Upper at hn
  push Not at hn
  choose r hr using hn
  obtain ⟨D,hD,hskip⟩ := sparse_cofinal r
  obtain ⟨e,hem,heD,he⟩ := h D hD
  have hc : Order.cof (Point θ) = θ := (Ordinal.cof_toType _).trans ht.cof_ord
  obtain ⟨g,hg,hg'⟩ := he.exact (hi.trans_eq hc.symm)
  have hgp : Good J (fun t => f (e t)) θ :=
    hg.good (J.eventually_mono hg' fun _ p => (p.trans hc).ge)
  obtain ⟨x,hx⟩ := hgp.projects S hS (fun t => hT (e t))
  obtain ⟨y,hy⟩ := exists_gt x
  exact hr _ ((hf (hskip _ (heD (mem_range_self x)) _ (heD (mem_range_self y)) (hem hy))).trans
    (hx y))

/-- Star at the cofinality can be witnessed by a cofinal subsequence,
even when the ambient order is not itself a cardinal. -/
theorem Star.cofinal [WellFoundedLT X] (hs : Star J f (Order.cof X)) :
    ∃ e : Point (Order.cof X) → X, StrictMono e ∧ IsCofinal (range e) ∧
      StronglyIncreasing J (fun t => f (e t)) := by
  obtain ⟨a,ha,hco⟩ := fundamental (T := X) rfl
  obtain ⟨e,hem,her,he⟩ := hs _ hco
  choose b hb using fun t => her (mem_range_self (f := e) t)
  have hm : StrictMono b := fun s t h =>
    ha.lt_iff_lt.mp (by rw [hb,hb]; exact hem h)
  refine ⟨e,hem,?_,he⟩
  intro x
  obtain ⟨_,⟨t,rfl⟩,hx⟩ := hco x
  exact ⟨e t,mem_range_self _,hx.trans ((ha.monotone (hm.id_le t)).trans_eq (hb t))⟩

theorem StronglyIncreasing.subsequence_exact [NoMaxOrder X] [Nonempty X]
    {Y : Type u} [LinearOrder Y] [Nonempty Y] [NoMaxOrder Y] {e : Y → X}
    (h : StronglyIncreasing J (fun t => f (e t))) (he : IsCofinal (range e))
    (hf : Increasing J f) (hi : #I < Order.cof Y) :
    ∃ g, ExactUpper J f g ∧ J.Eventually fun i => (g i).cof = Order.cof Y := by
  obtain ⟨g,hg,hc⟩ := h.exact hi
  refine ⟨g,hg.iff_interleaved.mpr ⟨fun x => ?_,fun t => ?_⟩,hc⟩
  · obtain ⟨y,hxy⟩ := exists_gt x
    obtain ⟨_,⟨t,rfl⟩,hyt⟩ := he y
    exact ⟨t,hf (hxy.trans_le hyt)⟩
  obtain ⟨x,hx⟩ := exists_gt (e t)
  exact ⟨x,hf hx⟩

/-- Exercise 2.6: at a regular length above the number of factors no
additional one-successor gap is needed. -/
theorem strong_iff_exact {r : Point θ → I → Ordinal.{u}}
    (hr : Increasing J r) (ht : θ.IsRegular) (hi : #I < θ) :
    (∃ e : Point θ → Point θ, StrictMono e ∧ StronglyIncreasing J (fun t => r (e t))) ↔
      ∃ g, ExactUpper J r g ∧ J.Eventually fun i => (g i).cof = θ := by
  letI := Cardinal.noMaxOrder ht.aleph0_le
  letI := point_nonempty ht
  have hc : Order.cof (Point θ) = θ := (Ordinal.cof_toType _).trans ht.cof_ord
  constructor
  · rintro ⟨e,hem,he⟩
    have hco : IsCofinal (range e) := fun x => ⟨e x,mem_range_self _,hem.id_le x⟩
    obtain ⟨g,hg,hg'⟩ := he.subsequence_exact hco hr (hi.trans_eq hc.symm)
    exact ⟨g,hg,J.eventually_mono hg' fun _ p => p.trans hc⟩
  rintro ⟨g,hg,hg'⟩
  have h := hg.good (κ := θ) (J.eventually_mono hg' fun _ p => p.ge)
  obtain ⟨e,hem,_,he⟩ := h.star hr ht hc.ge univ (fun x => ⟨x,mem_univ _,le_rfl⟩)
  exact ⟨e,hem,he⟩

theorem strong_iff_interleaved {r : Point θ → I → Ordinal.{u}}
    (hr : Increasing J r) (ht : θ.IsRegular) (hi : #I < θ) :
    (∃ e : Point θ → Point θ, StrictMono e ∧ StronglyIncreasing J (fun t => r (e t))) ↔
      ∃ q : Point θ → I → Ordinal.{u}, (∀ i, StrictMono fun t => q t i) ∧
        Interleaved J r q := by
  rw [strong_iff_exact hr ht hi,← uniform_exact_iff_interleaved ht hi]
  exact ⟨fun ⟨_,he,hc⟩ => he.uniformize ht hc,fun ⟨g,he,hc⟩ =>
    ⟨g,he,J.eventually_of_forall hc⟩⟩

/-- Theorem 2.15. For the bounding projection implication the
cofinality of the full sequence exceeds the successor of the number
of coordinates. The intermediate regular θ is allowed at either end. -/
theorem star_iff_projects_good [WellFoundedLT X] (hf : Increasing J f)
    (ht : θ.IsRegular) (hi : #I < θ) (hx : θ ≤ Order.cof X)
    (h : Order.succ #I < Order.cof X) :
    (Star J f θ ↔ Projects J f θ) ∧ (Projects J f θ ↔ Good J f θ) := by
  have hk := one_lt_aleph0.trans_le (ht.aleph0_le.trans hx)
  letI : Nonempty X := Cardinal.mk_ne_zero_iff.mp
    ((zero_lt_one.trans hk).trans_le (Order.cof_le_cardinalMk X)).ne'
  letI : NoMaxOrder X := ⟨fun x => by
    by_contra! hn
    exact hk.not_ge (Order.cof_le_one_iff.mpr ⟨x,hn⟩)⟩
  have imp (hp : Projects J f θ) : Good J f θ := by
    rcases finite_or_infinite I with hI|hI
    · obtain ⟨g,he,hg⟩ := hf.good_finite (hi.trans_le hx)
      exact ⟨g,he,fun i => hx.trans (hg i)⟩
    exact hp.good hf hi h
  exact ⟨⟨fun H => H.projects hf ht hi,fun H => (imp H).star hf ht hx⟩,
    ⟨imp,fun H => H.projects⟩⟩

/-- Definition 2.10: only bound the rows *modulo J* by the
coordinatewise supremum, not by one pointwise ceiling. -/
def BoundingProjection (J : Ideal I) (f : X → I → Ordinal.{u}) (θ : Cardinal.{u}) : Prop :=
  ∀ S : I → Set Ordinal.{u}, (∀ i, #(S i) < lift.{u+1} θ) →
    Upper J f (fun i => sSup (S i)) →
      ∃ x, Upper J f (fun i => project (S i) (f x i))

def EverywhereProjection (J : Ideal I) (f : X → I → Ordinal.{u}) (θ : Cardinal.{u}) : Prop :=
  ∀ S : I → Set Ordinal.{u}, (∀ i, #(S i) < lift.{u+1} θ) →
    (∀ x i, f x i < sSup (S i)) →
      ∃ x, Upper J f (fun i => project (S i) (f x i))

omit [LinearOrder X] in
/-- Supremum-bounded grids and total grids yield the same property:
adjoin one columnwise ceiling, and compare the projections in the
direction which preserves an upper bound. -/
theorem projects_iff_sup (ht : ℵ₀ ≤ θ) :
    (Projects J f θ ↔ BoundingProjection J f θ) ∧
      (BoundingProjection J f θ ↔ EverywhereProjection J f θ) := by
  let c (i) := ⨆ x, f x i + 1
  have enlarge (S : I → Set Ordinal.{u}) (hS : ∀ i, #(S i) < lift.{u+1} θ) :
      ∀ i, #(insert (c i) (S i) : Set Ordinal.{u}) < lift.{u+1} θ :=
    fun i => small_insert ht (hS i) _
  have hc (x i) : f x i < c i := Ordinal.lt_iSup_add_one _ _
  have A (hp : Projects J f θ) : BoundingProjection J f θ := by
    intro S hS hu
    obtain ⟨x,hx⟩ := hp _ (enlarge S hS) (fun y i => ⟨_,mem_insert _ _,(hc y i).le⟩)
    refine ⟨x,fun y => J.eventually_mono (J.eventually_and (hx y) (hu x)) ?_⟩
    intro i h
    have e : ∃ b ∈ S i, f x i ≤ b := by
      by_contra! hn
      exact h.2.not_ge (csSup_le' fun b hb => (hn b hb).le)
    exact h.1.trans_le (project_le (mem_insert_of_mem _ (project_spec e).1) (project_spec e).2)
  have B (hp : BoundingProjection J f θ) : EverywhereProjection J f θ :=
    fun S hS hu => hp S hS (fun x => J.eventually_of_forall (hu x))
  have C (hp : EverywhereProjection J f θ) : Projects J f θ := by
    intro S hS hu
    have H (i) : BddAbove (insert (c i) (S i)) := by
      rw [Ordinal.bddAbove_iff_small,small_iff_lift_mk_lt_univ,Cardinal.lift_id]
      exact (enlarge S hS i).trans (lift_lt_univ _)
    obtain ⟨x,hx⟩ := hp _ (enlarge S hS)
      (fun y i => (hc y i).trans_le (le_csSup (H i) (mem_insert _ _)))
    exact ⟨x,fun y => J.eventually_mono (hx y) fun i h =>
      h.trans_le (project_le (mem_insert_of_mem _ (project_spec (hu x i)).1)
        (project_spec (hu x i)).2)⟩
  exact ⟨⟨A,fun h => C (B h)⟩,⟨B,fun h => A (C h)⟩⟩

omit [LinearOrder X] in
/-- Exercise 2.11: a rowwise change on small sets does not affect
the bounding projection property. No common exceptional set is required. -/
theorem BoundingProjection.congr (h : BoundingProjection J f θ)
    (he : ∀ x, J.Eventually fun i => f x i = d x i) : BoundingProjection J d θ := by
  intro S hS hu
  obtain ⟨x,hx⟩ := h S hS (fun y =>
    J.eventually_mono (J.eventually_and (he y) (hu y)) fun _ p => p.1.trans_lt p.2)
  refine ⟨x,fun y => J.eventually_mono
    (J.eventually_and (hx y) (J.eventually_and (he y) (he x))) ?_⟩
  intro i p
  exact p.2.1.symm.trans_lt (p.1.trans_eq (congrArg (project (S i)) p.2.2))

/-- Lemma 2.12 does not need the successor gap of Theorem 2.15. -/
theorem Star.boundingProjection [WellFoundedLT X] (h : Star J f θ) (hf : Increasing J f)
    (ht : θ.IsRegular) (hi : #I < θ) : BoundingProjection J f θ :=
  (projects_iff_sup ht.aleph0_le).1.mp (h.projects hf ht hi)

theorem star_iff_bounding_projection [WellFoundedLT X] (hf : Increasing J f)
    (ht : θ.IsRegular) (hi : #I < θ) (hx : θ ≤ Order.cof X)
    (h : Order.succ #I < Order.cof X) :
    (Star J f θ ↔ BoundingProjection J f θ) ∧
    (BoundingProjection J f θ ↔ ∃ g, ExactUpper J f g ∧
      J.Eventually fun i => θ ≤ (g i).cof) := by
  obtain ⟨ha,hb⟩ := star_iff_projects_good hf ht hi hx h
  have he := (projects_iff_sup (J := J) (f := f) ht.aleph0_le).1
  refine ⟨ha.trans he,he.symm.trans (hb.trans ?_)⟩
  exact ⟨fun ⟨g,hg,hc⟩ => ⟨g,hg,J.eventually_of_forall hc⟩,
    fun ⟨_,hg,hc⟩ => hg.good hc⟩

end OrdinalProduct
end InfinitaryCombinatorics.PCF
