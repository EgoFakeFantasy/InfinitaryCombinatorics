import InfinitaryCombinatorics.PCF.LocalExact

/-!
# Stationarily many local exact bounds

Lambie-Hanson, *Good and bad points in scales*, Fact 7.13.
The ambient well-order need not be an initial ordinal or regular.
The ideal is arbitrary. We include finite and empty coordinate sets.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {J : Ideal I} {θ : Cardinal.{u}} {f : X → I → Ordinal.{u}}

variable [LinearOrder X]

/-- For each non-negligible coordinate, every eventual statement holds
there. The converse holds on a finite index set. -/
theorem on_essential {P : I → Prop} (hp : J.Eventually P)
    {i} (h : ¬ J.Small (fun j => j = i)) : P i := by
  by_contra hn
  exact h (J.subset_small hp fun _ he => he.symm ▸ hn)

theorem eventually_on_finite [Finite I] {P : I → Prop}
    (hp : ∀ i, ¬ J.Small (fun j => j = i) → P i) : J.Eventually P := by
  letI := Fintype.ofFinite I
  have hh : J.Small (fun i => ∃ k ∈ Finset.univ, i = k ∧ ¬ P k) := by
    apply (J.finset_small_iff Finset.univ (fun k i => i = k ∧ ¬ P k)).mpr
    intro k _
    by_cases h : J.Small (fun j => j = k)
    · exact J.subset_small h fun _ p => p.1
    exact J.subset_small J.empty_small fun _ p => p.2 (hp k h)
  exact J.subset_small hh fun i hi => ⟨i,Finset.mem_univ i,rfl,hi⟩

/-- No long-sequence theorem is needed on finitely many coordinates. -/
theorem Increasing.good_finite [Finite I] [Nonempty X] [NoMaxOrder X] (hf : Increasing J f)
    (hi : #I < Order.cof X) : Good J f (Order.cof X) := by
  classical
  let g (i : I) := ⨆ x, f x i
  have mono (i) (h : ¬ J.Small (fun j => j = i)) : StrictMono (fun x => f x i) :=
    fun _ _ hxy => on_essential (hf hxy) h
  suffices he : ExactUpper J f g from
    he.good (eventually_on_finite fun i h => (Ordinal.cof_iSup (mono i h)).ge)
  constructor
  · intro x
    obtain ⟨y,hy⟩ := exists_gt x
    exact J.eventually_mono (hf hy) fun i h => h.trans_le (Ordinal.le_iSup _ y)
  intro t ht
  have pick (i) : ∃ x, ¬ J.Small (fun j => j = i) → t i < f x i := by
    by_cases h : J.Small (fun j => j = i)
    · obtain ⟨x⟩ := ‹Nonempty X›
      exact ⟨x,fun hn => False.elim (hn h)⟩
    obtain ⟨x,hx⟩ := Ordinal.lt_iSup_iff.mp (show t i < ⨆ x, f x i from on_essential ht h)
    exact ⟨x,fun _ => hx⟩
  choose d hd using pick
  obtain ⟨x,hx⟩ := bound_family hi d
  exact ⟨x,eventually_on_finite fun i h => (hd i h).trans (mono i h (hx i))⟩

/-- A cofinal set skipping prescribed witnesses. This construction
does not assume that all bounded initial segments have small size. -/
theorem sparse_cofinal [WellFoundedLT X] (r : X → X) :
    ∃ D : Set X, IsCofinal D ∧ ∀ x ∈ D, ∀ y ∈ D, x < y → r x < y := by
  obtain ⟨a,_,ha⟩ := fundamental (T := X) rfl
  have step (t : Point (Order.cof X)) (p : ∀ s, s < t → X) :
      ∃ y, a t ≤ y ∧ ∀ s h, p s h < y ∧ r (p s h) < y := by
    obtain ⟨b,hb⟩ := bound_family (initial_small t)
      (fun s : Iio t => max (p s s.property) (r (p s s.property)))
    exact ⟨max (a t) b,le_max_left ..,fun s h =>
      max_lt_iff.mp ((hb ⟨s,h⟩).trans_le (le_max_right ..))⟩
  let d : Point (Order.cof X) → X :=
    WellFounded.fix wellFounded_lt fun t p => (step t p).choose
  have spec (t) : a t ≤ d t ∧ ∀ s < t, d s < d t ∧ r (d s) < d t := by
    have e : d t = (step t (fun s _ => d s)).choose := WellFounded.fix_eq _ _ _
    rw [e]
    exact (step t _).choose_spec
  have hm : StrictMono d := fun s t h => ((spec t).2 s h).1
  refine ⟨range d,fun x => ?_,?_⟩
  · obtain ⟨_,⟨t,rfl⟩,h⟩ := ha x
    exact ⟨d t,mem_range_self _,h.trans (spec t).1⟩
  rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ h
  exact ((spec t).2 s (hm.lt_iff_lt.mp h)).2

def UniformPoints (J : Ideal I) (f : X → I → Ordinal.{u}) (θ : Cardinal.{u}) : Set X :=
  {δ | Order.cof (Iio δ) = θ ∧ ∃ g, ExactUpper J (fun x : Iio δ => f x.val) g ∧
    ∀ i, (g i).cof = θ}

theorem projects_of_stationary [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    (hc : ℵ₀ < Order.cof X) (hf : Increasing J f) (hs : Stationary (UniformPoints J f θ)) :
    Projects J f θ := by
  intro S hS hT
  by_contra hn
  unfold Upper at hn
  push Not at hn
  choose r hr using hn
  obtain ⟨D,hD,hskip⟩ := sparse_cofinal r
  obtain ⟨δ,⟨_,g,hg,hg'⟩,_,hδ⟩ := hs _ (PcfProject.strictLimitPoints_isClub hc.ne' hD)
  have good : Good J (fun x : Iio δ => f x.val) θ := ⟨g,hg,fun i => (hg' i).ge⟩
  obtain ⟨x,hx⟩ := good.projects S hS (fun x => hT x.val)
  obtain ⟨y,hy,hxy,hyδ⟩ := hδ x.val x.property
  obtain ⟨z,hz,hyz,hzδ⟩ := hδ y hyδ
  apply hr y
  have hp := hx ⟨r y,(hskip y hy z hz hyz).trans hzδ⟩
  exact J.eventually_mono (J.eventually_and hp (hf hxy)) fun i p =>
    p.1.trans_le (project_le (project_spec (hT y i)).1
      (p.2.le.trans (project_spec (hT y i)).2))

/-- Read an exact bound of cofinalities at least θ along any
cofinal set. The first inequalities hold pointwise in the ordinal
product, whereas both sandwich inequalities are only modulo J. -/
theorem Good.sandwich [NoMaxOrder X] (hg : Good J f θ) (hf : Increasing J f)
    (ht : θ.IsRegular) (hx : θ ≤ Order.cof X) {D : Set X} (hd : IsCofinal D) :
    ∃ (d : Point θ → X) (q : Point θ → I → Ordinal.{u}),
      StrictMono d ∧ range d ⊆ D ∧ (∀ i, StrictMono fun t => q t i) ∧
      (∀ t, LtMod J (q t) (f (d t))) ∧ ∀ ⦃s t⦄, s < t → LtMod J (f (d s)) (q t) := by
  classical
  obtain ⟨g,he,hg'⟩ := hg
  let Y := X × (I → Ordinal.{u})
  let trim (z : Ordinal.{u}) (i : I) := if z < g i then z else 0
  have lim (i) : Order.IsSuccLimit (g i) :=
    Ordinal.one_lt_cof_iff.mp (one_lt_aleph0.trans_le (ht.aleph0_le.trans (hg' i)))
  have below (z i) : trim z i < g i := by
    unfold trim
    split
    · assumption
    exact (lim i).bot_lt
  have step (t : Point θ) (p : ∀ s, s < t → Y) :
      ∃ y : Y, y.1 ∈ D ∧ (∀ i, y.2 i < g i) ∧ LtMod J y.2 (f y.1) ∧
        ∀ s h, (p s h).1 < y.1 ∧ (∀ i, trim ((p s h).2 i) i < y.2 i) ∧
          LtMod J (f (p s h).1) y.2 := by
    let v (i : I) (s : Iio t) :=
      max (trim ((p s s.property).2 i) i) (trim (f (p s s.property).1 i) i)
    let a i := Order.succ (⨆ s : Iio t, v i s)
    have ha (i) : a i < g i :=
      (lim i).succ_lt (Ordinal.iSup_lt_of_lt_cof ((initial_small t).trans_le (hg' i))
        (fun _ => max_lt (below _ i) (below _ i)))
    have hb (i) (s : Iio t) : v i s < a i :=
      (Ordinal.le_iSup (v i) s).trans_lt (Order.lt_succ _)
    obtain ⟨x,hx'⟩ := he.2 _ (J.eventually_of_forall ha)
    obtain ⟨b,hb'⟩ := bound_family ((initial_small t).trans_le hx)
      (fun s : Iio t => (p s s.property).1)
    obtain ⟨c,hc⟩ := exists_gt x
    obtain ⟨z,hz,hz'⟩ := hd (max b c)
    refine ⟨(z,a),hz,ha,hx'.trans (hf (hc.trans_le ((le_max_right ..).trans hz'))),
      fun s h => ⟨(hb' ⟨s,h⟩).trans_le ((le_max_left ..).trans hz'),
        fun i => (max_lt_iff.mp (hb i ⟨s,h⟩)).1,?_⟩⟩
    apply J.eventually_mono (he.1 (p s h).1)
    intro i hi
    have H : trim (f (p s h).1 i) i < a i := (max_lt_iff.mp (hb i ⟨s,h⟩)).2
    rwa [show trim (f (p s h).1 i) i = _ from if_pos hi] at H
  let r : Point θ → Y := WellFounded.fix wellFounded_lt fun t p => (step t p).choose
  have H (t) : (r t).1 ∈ D ∧ (∀ i, (r t).2 i < g i) ∧ LtMod J (r t).2 (f (r t).1) ∧
      ∀ s < t, (r s).1 < (r t).1 ∧ (∀ i, trim ((r s).2 i) i < (r t).2 i) ∧
        LtMod J (f (r s).1) (r t).2 := by
    have eq : r t = (step t (fun s _ => r s)).choose := WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step t _).choose_spec
  refine ⟨fun t => (r t).1,fun t => (r t).2,fun s t h => ((H t).2.2.2 s h).1,
    range_subset_iff.mpr fun t => (H t).1,fun i s t h => ?_,fun t => (H t).2.2.1,
    fun {s t} h => ((H t).2.2.2 s h).2.2⟩
  simpa only [trim,if_pos ((H s).2.1 i)] using ((H t).2.2.2 s h).2.1 i

theorem Good.stationary_uniform [WellFoundedLT X] [Nonempty X] [NoMaxOrder X]
    (hg : Good J f θ) (hf : Increasing J f) (ht : θ.IsRegular)
    (hi : #I < θ) (hx : θ < Order.cof X) : Stationary (UniformPoints J f θ) := by
  classical
  letI := WellFoundedLT.toOrderBot X
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  letI := point_nonempty ht
  letI := Cardinal.noMaxOrder ht.aleph0_le
  intro D hd
  obtain ⟨d,q,hm,hdD,hq,hqf,hfq⟩ := hg.sandwich hf ht hx.le hd.isCofinal
  have hb : BddAbove (range d) := BddAbove.of_not_isCofinal fun h =>
    hx.not_ge ((Order.cof_le h).trans (mk_range_le.trans (mk_ord_toType _).le))
  let δ := sSup (range d)
  obtain ⟨hlt,hc⟩ := sup_cofinality ht hm hb
  have co (x) (h : x < δ) : ∃ t, x < d t := by
    obtain ⟨_,⟨t,rfl⟩,h'⟩ := (lt_csSup_iff hb (range_nonempty d)).mp h
    exact ⟨t,h'⟩
  refine ⟨δ,⟨hc,(uniform_exact_iff_interleaved ht hi).mpr ⟨q,hq,?_,
    fun t => ⟨⟨d t,hlt t⟩,hqf t⟩⟩⟩,?_⟩
  · intro x
    obtain ⟨s,hs⟩ := co x.val x.property
    obtain ⟨t,hst⟩ := exists_gt s
    exact ⟨t,(hf hs).trans (hfq hst)⟩
  apply PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
  obtain ⟨s⟩ := ‹Nonempty (Point θ)›
  refine ⟨⟨_,hlt s⟩,fun x hx' => ?_⟩
  obtain ⟨t,h⟩ := co x hx'
  exact ⟨d t,hdD (mem_range_self _),h,hlt t⟩

/-- Crucially, the global conclusion asks for cofinalities *at least*
θ. The stationarily frequent initial segments have *exactly* θ. -/
theorem stationary_uniform_iff [WellFoundedLT X] (hf : Increasing J f)
    (ht : θ.IsRegular) (hi : #I < θ) (hx : θ < Order.cof X) :
    Stationary (UniformPoints J f θ) ↔ Good J f θ := by
  have hk := ht.aleph0_le.trans_lt hx
  letI : Nonempty X := Cardinal.mk_ne_zero_iff.mp
    ((aleph0_pos.trans hk).trans_le (Order.cof_le_cardinalMk X)).ne'
  letI : NoMaxOrder X := ⟨fun x => by
    by_contra! hn
    exact (one_lt_aleph0.trans hk).not_ge (Order.cof_le_one_iff.mpr ⟨x,hn⟩)⟩
  refine ⟨fun h => ?_,fun h => h.stationary_uniform hf ht hi hx⟩
  rcases finite_or_infinite I with hI|hI
  · obtain ⟨g,he,hg⟩ := hf.good_finite (hi.trans hx)
    exact ⟨g,he,fun i => hx.le.trans (hg i)⟩
  exact (projects_of_stationary hk hf h).good hf hi ((Order.succ_le_of_lt hi).trans_lt hx)

end OrdinalProduct
end InfinitaryCombinatorics.PCF
