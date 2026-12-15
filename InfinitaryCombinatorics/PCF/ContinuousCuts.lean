import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Simultaneous continuous cuts in products

Given a request on sections which may depend on the entire earlier history,
we build a normal chain in every coordinate, closed under the request.
The club envelope of a map into the product reads its values along any
normal path to a fixed cut. The bound is chosen *before* the path.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {δ κ : Cardinal.{u}}

/-- A continuous strictly increasing sequence with the specified strict supremum. -/
structure ContinuousCut (w : Point δ → Point κ) (q : Point κ) : Prop where
  normal : Order.IsNormal w
  lt : ∀ t, w t < q
  cofinal : ∀ z < q, ∃ t, z < w t

theorem continuous_cut_exists (hd : δ.IsRegular) (hk : κ.IsRegular) (h : δ < κ)
    {w : Point δ → Point κ} (hw : Order.IsNormal w) :
    ∃ q, ContinuousCut w q := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨b,hb⟩ := strict_bound hk ((mk_ord_toType _).trans_lt h) w
  obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {q | ∀ t, w t ≤ q}
    ⟨b,fun t => (hb t).le⟩
  refine ⟨q,hw,?_,?_⟩
  · intro t
    obtain ⟨s,hs⟩ := exists_gt t
    exact (hw.strictMono hs).trans_le (hq s)
  · intro z hz
    by_contra! hn
    exact hmin z hn hz

variable {w : Point δ → Point κ} {q : Point κ}

/-- Normal and cofinal as a map into the initial segment. -/
theorem ContinuousCut.into (h : ContinuousCut w q) :
    Order.IsNormal (fun t => (⟨w t,h.lt t⟩ : Iio q)) ∧
    IsCofinal (range fun t => (⟨w t,h.lt t⟩ : Iio q)) := by
  refine ⟨⟨fun _ _ e => h.normal.strictMono e,?_⟩,?_⟩
  · intro t ht z hz
    apply h.normal.mem_lowerBounds_upperBounds_of_isSuccLimit ht
    rintro _ ⟨s,hs,rfl⟩
    exact hz (mem_image_of_mem _ hs)
  · intro z
    obtain ⟨t,ht⟩ := h.cofinal _ z.property
    exact ⟨_,mem_range_self t,ht.le⟩

theorem ContinuousCut.cof (h : ContinuousCut w q) (hd : δ.IsRegular) :
    Order.cof (Iio q) = δ :=
  (Order.cof_congr_of_strictMono h.into.1.strictMono h.into.2).symm.trans
    ((Ordinal.cof_toType _).trans hd.cof_ord)

/-- At every stage t the operation sees all earlier sections as well as
the current section. All its outputs are strictly exceeded pointwise at
every later stage. There is no size condition on the index type I. -/
theorem continuous_history (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hp : ∀ i, δ < a i)
    (F : ∀ t : Point δ, (Iio t → Section a) → Section a → Section a) :
    ∃ (r : Point δ → Section a) (c : Section a),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      ∀ t u, t < u → ∀ i, F t (fun z => r z.val) (r t) i < r u i := by
  classical
  let demand (t : Point δ) (v : Iio t → Section a) (s : Iio t) (i : I) :=
    max (v s i) (F s.val (fun z => v ⟨z.val,lt_trans (mem_Iio.mp z.property) (mem_Iio.mp s.property)⟩) (v s) i)
  have step (t : Point δ) (v : Iio t → Section a) (i : I) :
      ∃ q, (∀ s : Iio t, demand t v s i < q) ∧
        ∀ z, (∀ s : Iio t, demand t v s i < z) → q ≤ z := by
    obtain ⟨b,hb⟩ := strict_bound (hr i) ((initial_small t).trans (hp i))
      (fun s : Iio t => demand t v s i)
    obtain ⟨q,hq,hmin⟩ := wellFounded_lt.has_min {q | ∀ s : Iio t, demand t v s i < q}
      ⟨b,hb⟩
    exact ⟨q,hq,fun z hz => le_of_not_gt (hmin z hz)⟩
  let r : Point δ → Section a := wellFounded_lt.fix fun t v i =>
    (step t (fun z => v z.val z.property) i).choose
  have spec (t : Point δ) (i : I) :
      (∀ s : Iio t, demand t (fun z => r z.val) s i < r t i) ∧
      ∀ y, (∀ s : Iio t, demand t (fun z => r z.val) s i < y) → r t i ≤ y := by
    have eq : r t = fun i => (step t (fun z => r z.val) i).choose :=
      WellFounded.fix_eq _ _ _
    rw [eq]
    exact (step t (fun z => r z.val) i).choose_spec
  have hn (i) : Order.IsNormal (fun t => r t i) := by
    refine ⟨fun s t h => (le_max_left _ _).trans_lt ((spec t i).1 ⟨s,h⟩),?_⟩
    intro t ht z hz
    apply (spec t i).2
    intro s
    obtain ⟨u,hsu,hut⟩ := ht.lt_iff_exists_lt.mp s.property
    exact ((spec u i).1 ⟨s.val,hsu⟩).trans_le (hz (mem_image_of_mem _ hut))
  choose c hc using fun i => continuous_cut_exists hd (hr i) (hp i) (hn i)
  exact ⟨r,c,hc,fun t u h i => (le_max_right _ _).trans_lt ((spec u i).1 ⟨t,h⟩)⟩

/-- The envelope e(q) bounds f on a club along *every* normal cofinal
path to q of length δ. The set of relevant cuts can have arbitrary size. -/
theorem club_envelope (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hp : ∀ i, δ < a i) (f : Point κ → Section a) :
    ∃ e : Point κ → Section a, ∀ q (w : Point δ → Point κ), ContinuousCut w q →
      ∃ D : Set (Point δ), IsClub D ∧ ∀ t ∈ D, ∀ i, f (w t) i < e q i := by
  classical
  suffices ∀ q : Point κ, ∃ b : Section a, ∀ w : Point δ → Point κ, ContinuousCut w q →
      ∃ D : Set (Point δ), IsClub D ∧ ∀ t ∈ D, ∀ i, f (w t) i < b i by
    choose e he using this
    exact ⟨e,he⟩
  intro q
  by_cases h : ∃ u : Point δ → Point κ, ContinuousCut u q
  · obtain ⟨u,hc⟩ := h
    obtain ⟨b,hb⟩ := section_bound hr (fun i => (mk_ord_toType _).trans_lt (hp i))
      (fun t => f (u t))
    have he := isClub_range_of_isNormal_of_isCofinal hc.into.1 hc.into.2
    refine ⟨b,fun w hw => ⟨_,isClub_preimage_of_isNormal_of_isCofinal
      hw.into.1 hw.into.2 ((hw.cof hd).trans_ne hu.ne') he,?_⟩⟩
    rintro t ⟨s,hs⟩ i
    have eq : u s = w t := congrArg Subtype.val hs
    rw [← eq]
    exact hb s i
  exact ⟨f q,fun w hw => (h ⟨w,hw⟩).elim⟩

/-- A single stage sees every coordinate at which g falls short of the cut. -/
theorem ContinuousCut.catch_below (hd : δ.IsRegular) (hi : #I < δ)
    {r : Point δ → Section a} {c : Section a}
    (hc : ∀ i, ContinuousCut (fun t => r t i) (c i)) (g : Section a) :
    ∃ t : Point δ, ∀ u ≥ t, ∀ i, g i < c i → g i < r u i := by
  classical
  obtain ⟨t₀⟩ := point_nonempty hd
  have h (i) : ∃ t, g i < c i → g i < r t i := by
    by_cases h : g i < c i
    · obtain ⟨t,ht⟩ := (hc i).cofinal _ h
      exact ⟨t,fun _ => ht⟩
    exact ⟨t₀,fun hi => (h hi).elim⟩
  choose p hp using h
  obtain ⟨t,ht⟩ := strict_bound hd hi p
  exact ⟨t,fun u hu i h => (hp i h).trans
    ((hc i).normal.strictMono ((ht i).trans_le hu))⟩

/-- Simultaneous projection at a cut. A row may be requested after any
amount of earlier work, provided each single batch is small. On a club of
stages, every later comparison in a requested row gives a lower bound
on the envelope at the final cut. The whole row space X need not be small. -/
theorem diagonal_envelope {b : X → Cardinal.{u}}
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (hi : #I < δ) (hp : ∀ i, δ < a i)
    (f : ∀ x, Point (b x) → Section a) :
    ∃ e : ∀ x, Point (b x) → Section a,
      ∀ (r : Point δ → Section a) (c : Section a)
        (w : Point δ → Section b) (q : Section b),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ x, ContinuousCut (fun t => w t x) (q x)) →
        ∀ A : Point δ → Set X, (∀ s, #(A s) < δ) →
        ∃ D : Set (Point δ), IsClub D ∧
          ∀ s t u, s < t → t < u → t ∈ D → u ∈ D → ∀ x ∈ A s, ∀ i,
            r t i < f x (w u x) i → c i ≤ e x (q x) i := by
  classical
  choose e he using fun x => club_envelope hr hd hu hp (f x)
  refine ⟨e,fun r c w q hc hq A hA => ?_⟩
  choose D hD hlt using fun x => he x (q x) _ (hq x)
  choose p hp' using fun x => ContinuousCut.catch_below hd hi hc (e x (q x))
  let C (s) := ⋂ x : A s, D x.val ∩ Ici (p x.val)
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hu' := hco.trans_ne hu.ne'
  have hC (s) : IsClub (C s) :=
    IsClub.iInter hu' (by simpa only [lift_id,hco] using hA s)
      (fun x => IsClub.inter hu' (hD x.val) (PcfProject.isClub_Ici _))
  have hdiag := diagonalClubHypothesis_of_small_initial_segments hu'
    (smallInitialSegments_ord_toType_of_isRegular hd) C hC
  refine ⟨_,hdiag,?_⟩
  intro s t u hst htu ht hu x hx i h
  have ht' := mem_iInter.mp (diagonalInter_mem ht hst) (⟨x,hx⟩ : A s)
  have hu'' := mem_iInter.mp (diagonalInter_mem hu (hst.trans htu)) (⟨x,hx⟩ : A s)
  exact le_of_not_gt fun hn => (hp' x t ht'.2 i hn).not_ge
    (h.trans (hlt x u hu''.1 i)).le

/-- Fix a scale and a regular δ between the domain size and its length.
One operation on sections suffices to make the characteristic function
of any eventually closed δ-chain readable, modulo the original ideal,
from one point of the scale. Both maps are fixed in advance. -/
theorem read_continuous_cut {J : Ideal I} {τ : Cardinal.{u}}
    (hd : δ.IsRegular) (hi : #I < δ) (ht : τ.IsRegular) (hl : δ < τ)
    (s : PointwiseStrictScale (frame a J) (length τ)) :
    ∃ (e : Point τ → Section a) (F : Section a → Section a),
      ∀ (r : Point δ → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∃ t₀, ∀ t ≥ t₀, ∀ i, F (r t) i < c i) →
        ∃ z, J.Eventually fun i => e z i = c i := by
  classical
  let f : Point τ → Section a := s.seq
  let U (z : Point τ) (v : Section a) :=
    ∀ y : Point τ, y < z → J.Eventually fun i => f y i < v i
  let L (z : Point τ) (v : Section a) :=
    U z v ∧ ∀ w, U z w → J.Eventually fun i => v i ≤ w i
  let e (z : Point τ) := if h : ∃ v, L z v then h.choose else (s.seq z : Section a)
  choose rnk hRank using fun v : Section a => s.cofinal v
  let rank : Section a → Point τ := rnk
  refine ⟨e,fun v => s.seq (rank v),?_⟩
  rintro r c hc ⟨t₀,hcl⟩
  obtain ⟨b,hb⟩ := strict_bound ht ((mk_ord_toType _).trans_lt hl)
    (fun t => rank (r t))
  obtain ⟨z,hz,hmin⟩ := wellFounded_lt.has_min
    {z : Point τ | ∀ t ≥ t₀, rank (r t) < z} ⟨b,fun t _ => hb t⟩
  have hcut : L z c := by
    constructor
    · intro y hy
      have hy' : ∃ t ≥ t₀, y ≤ rank (r t) := by
        by_contra! hn
        exact hmin y hn hy
      obtain ⟨t,he,hy'⟩ := hy'
      rcases hy'.eq_or_lt with rfl | h
      · exact J.eventually_of_forall (hcl t he)
      exact J.eventually_mono (s.increasing h) fun i hi =>
        (show f y i ≤ f (rank (r t)) i from hi.1).trans_lt (hcl t he i)
    · intro v hv
      obtain ⟨t,ht'⟩ := ContinuousCut.catch_below hd hi hc v
      let u := max t t₀
      apply J.eventually_mono (J.eventually_and (hRank (r u))
        (hv _ (hz u (le_max_right _ _))))
      exact fun i h => le_of_not_gt fun hn =>
        (ht' u (le_max_left _ _) i hn).not_ge ((show r u i ≤ f (rank (r u)) i from h.1).trans h.2.le)
  have he : L z (e z) := by
    have hex : ∃ v, L z v := ⟨c,hcut⟩
    have eq : e z = hex.choose := dif_pos hex
    rw [eq]
    exact hex.choose_spec
  exact ⟨z,J.eventually_mono (J.eventually_and (he.2 c hcut.1) (hcut.2 _ he.1))
    fun _ h => le_antisymm h.1 h.2⟩

end InfinitaryCombinatorics.PCF
