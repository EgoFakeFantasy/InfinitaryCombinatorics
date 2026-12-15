import InfinitaryCombinatorics.PCF.ApproachLadders

/-!
# Club-coherent charts at successors of regular cardinals

Give each proper initial segment of X a separate injection into μ.
In the chart of a fixed z, cutting at a club of indices i < μ produces
a small set that agrees with every chart *it reaches*, at the very same
index i. A prescribed small part of the segment can be retained throughout
the club. No coherence of the original injections is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X : Type u} [LinearOrder X] {μ : Cardinal.{u}}

/-- The part of the segment below z having codes strictly below i. -/
def chartSegment (e : X → X → Point μ) (z : X) (i : Point μ) : Set X :=
  {x | x < z ∧ e z x < i}

theorem chartSegment_small {e : X → X → Point μ}
    (he : ∀ z, InjOn (e z) (Iio z)) (z : X) (i : Point μ) :
    #(chartSegment e z i) < μ := by
  let f : chartSegment e z i → Iio i := fun x => ⟨e z x.val,x.property.2⟩
  have hf : Function.Injective f := fun x y h =>
    Subtype.ext (he z x.property.1 y.property.1 (congrArg Subtype.val h))
  exact (mk_le_of_injective hf).trans_lt (initial_small i)

theorem chartSegment_mono (e : X → X → Point μ) (z : X) :
    Monotone (chartSegment e z) :=
  fun _ _ h _ hx => ⟨hx.1,hx.2.trans_le h⟩

/-- Local coherence on a club. Emphasis: each z has its own club; the
conclusion is not a square sequence. -/
theorem chartSegment_club (hm : μ.IsRegular) (hu : ℵ₀ < μ)
    {e : X → X → Point μ} (he : ∀ z, InjOn (e z) (Iio z))
    {z : X} {U : Set X} (hU : U ⊆ Iio z) (hs : #U < μ) :
    ∃ C : Set (Point μ), IsClub C ∧ ∀ i ∈ C, U ⊆ chartSegment e z i ∧
      ∀ y ∈ chartSegment e z i, chartSegment e y i = chartSegment e z i ∩ Iio y := by
  letI := point_nonempty hm
  letI := Cardinal.noMaxOrder hm.aleph0_le
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hm hu
  obtain ⟨b,hb⟩ := strict_bound hm hs (fun x : U => e z x.val)
  have step (t : Point μ) : ∃ k, ∀ y ∈ chartSegment e z t,
      (∀ x ∈ chartSegment e y t, e z x < k) ∧
      (∀ x ∈ chartSegment e z t, e y x < k) := by
    have row (y : chartSegment e z t) : ∃ v,
        (∀ x ∈ chartSegment e y.val t, e z x < v) ∧
        (∀ x ∈ chartSegment e z t, e y.val x < v) := by
      obtain ⟨u,hu⟩ := strict_bound hm (chartSegment_small he y.val t)
        (fun x => e z x.val)
      obtain ⟨w,hw⟩ := strict_bound hm (chartSegment_small he z t)
        (fun x => e y.val x.val)
      exact ⟨max u w,fun x hx => (hu ⟨x,hx⟩).trans_le (le_max_left _ _),
        fun x hx => (hw ⟨x,hx⟩).trans_le (le_max_right _ _)⟩
    choose v hv using row
    obtain ⟨k,hk⟩ := strict_bound hm (chartSegment_small he z t) v
    exact ⟨k,fun y hy =>
      ⟨fun x hx => ((hv ⟨y,hy⟩).1 x hx).trans (hk _),
       fun x hx => ((hv ⟨y,hy⟩).2 x hx).trans (hk _)⟩⟩
  choose k hk using step
  have hd := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hm) (fun s => Ici (k s))
    (fun _ => PcfProject.isClub_Ici _)
  have hl := strictLimitPoints_isClub hn (show IsCofinal (univ : Set (Point μ)) from
    fun s => ⟨s,mem_univ _,le_rfl⟩)
  refine ⟨_,(hd.inter hn hl).inter hn (PcfProject.isClub_Ici b),fun i hi =>
    ⟨fun x hx => ⟨hU hx,(hb ⟨x,hx⟩).trans_le hi.2⟩,fun y hy => ?_⟩⟩
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ hi.1.2
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,hm⟩ := hi'.lt_iff_exists_lt.mp (max_lt hy.2 hx.2)
    have h' := (hk t y ⟨hy.1,(le_max_left _ _).trans_lt hm⟩).1 x
      ⟨hx.1,(le_max_right _ _).trans_lt hm⟩
    exact ⟨⟨hx.1.trans hy.1,h'.trans_le (hi.1.1 t ht)⟩,hx.1⟩
  · rintro ⟨hx,hl⟩
    obtain ⟨t,ht,hm⟩ := hi'.lt_iff_exists_lt.mp (max_lt hy.2 hx.2)
    have h' := (hk t y ⟨hy.1,(le_max_left _ _).trans_lt hm⟩).2 x
      ⟨hx.1,(le_max_right _ _).trans_lt hm⟩
    exact ⟨hl,h'.trans_le (hi.1.1 t ht)⟩

/-- For every proper segment of size at most μ, choose one injection.
Values above the segment are irrelevant. -/
theorem initial_charts (hm : μ.IsRegular) (hi : ∀ z : X, #(Iio z) ≤ μ) :
    ∃ e : X → X → Point μ, ∀ z, InjOn (e z) (Iio z) := by
  classical
  obtain ⟨m⟩ := point_nonempty hm
  have h (z : X) : Nonempty (Iio z ↪ Point μ) := (hi z).trans (mk_ord_toType _).ge
  let e z := (h z).some
  refine ⟨fun z x => if hx : x < z then e z ⟨x,hx⟩ else m,fun z x hx y hy he => ?_⟩
  simp only [dif_pos (mem_Iio.mp hx),dif_pos (mem_Iio.mp hy)] at he
  exact congrArg Subtype.val ((e z).injective he)

/-- At μ⁺ each point of cofinality below μ has a club of small cofinal
rows, each coherent at all its entries. The chart system is chosen once
for the entire successor. -/
theorem coherent_segments (hm : μ.IsRegular) (hu : ℵ₀ < μ) :
    ∃ B : Point (Order.succ μ) → Point μ → Set (Point (Order.succ μ)),
      (∀ z i, B z i ⊆ Iio z ∧ #(B z i) < μ) ∧ (∀ z, Monotone (B z)) ∧
      ∀ z, Order.cof (Iio z) < μ → ∃ C : Set (Point μ), IsClub C ∧
        ∀ i ∈ C, (∀ x < z, ∃ y ∈ B z i, x ≤ y) ∧ ∀ y ∈ B z i, B y i = B z i ∩ Iio y := by
  obtain ⟨e,he⟩ := initial_charts (X := Point (Order.succ μ)) hm
    (fun z => Order.lt_succ_iff.mp (initial_small z))
  refine ⟨chartSegment e,fun z i => ⟨fun _ hx => hx.1,chartSegment_small he z i⟩,
    chartSegment_mono e,fun z hz => ?_⟩
  obtain ⟨S,hs,heq⟩ := Order.exists_cof_eq (Iio z)
  have hU : Subtype.val '' S ⊆ Iio z := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨C,hC,h'⟩ := chartSegment_club hm hu he hU
    (mk_image_le.trans_lt (heq.trans_lt hz))
  refine ⟨C,hC,fun i hi => ⟨fun x hx => ?_,(h' i hi).2⟩⟩
  obtain ⟨y,hy,hxy⟩ := hs ⟨x,hx⟩
  exact ⟨y.val,(h' i hi).1 (mem_image_of_mem _ hy),hxy⟩

end InfinitaryCombinatorics.PCF
