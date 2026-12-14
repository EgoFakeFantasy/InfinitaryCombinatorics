import InfinitaryCombinatorics.PCF.SubsetPowers

/-!
# Capturing small targets by adaptive characteristic functions

The descent in Abraham–Magidor, *Cardinal Arithmetic*, §5, (I.38)–(I.39)
and Lemma 5.16. A hull of the target closes under earlier sections on
the coordinates it needs. The codebook need not read all coordinates.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {V : Set (Section a)}
  {κ θ μ : Cardinal.{u}}

/-- For one given target, every small part of its hull has its coordinates
read simultaneously. The choice of small part is made *after* the path
and its terminal value have been obtained. -/
theorem AdaptiveCuts.capture (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (ha : ∀ i, Order.succ θ < a i)
    (e : ∀ i, Point (a i) ↪ X) (f : X → X → X) (k : X → I)
    (S : Set X) (hs : #S ≤ θ) :
    ∃ (c : Section a) (r : Point (Order.succ θ) → Section a) (M : Set X),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧ S ⊆ M ∧
      (∀ y ∈ M, ∀ z ∈ M, f y z ∈ M) ∧
      (∀ x ∈ M, ∀ t, e (k x) (r t (k x)) ∈ M) ∧
      (∀ i x, e i x ∈ M → x < c i) ∧
      ∀ T ⊆ M, #T ≤ θ → ∃ v ∈ V, ∀ x ∈ T, v (k x) = c (k x) := by
  classical
  let δ := Order.succ θ
  have hd : δ.IsRegular := isRegular_succ ht
  let op : X ⊕ Section a → X ⊕ Section a → X ⊕ Section a
    | .inl x, .inl y => .inl (f x y)
    | .inl x, .inr v => .inl (e (k x) (v (k x)))
    | .inr v, _ => .inr v
  let P (t : Point δ) (v : Iio t → Section a) :=
    pairHull op (Sum.inl '' S ∪ range (Sum.inr ∘ v))
  let H (t : Point δ) (v : Iio t → Section a) := Sum.inl ⁻¹' P t v
  have hH (t : Point δ) (v : Iio t → Section a) : #↥(H t v) ≤ θ := by
    apply (mk_preimage_of_injective _ _ Sum.inl_injective).trans
    apply pairHull_size ht
    exact (mk_union_le _ _).trans ((add_le_add (mk_image_le.trans hs)
      (mk_range_le.trans (Order.lt_succ_iff.mp (initial_small t)))).trans_eq (add_eq_self ht))
  have hb (t : Point δ) (v : Iio t → Section a) (i : I) :
      ∃ y : Point (a i), ∀ x, e i x ∈ H t v → x < y := by
    obtain ⟨y,hy⟩ := strict_bound (hr i)
      ((mk_preimage_of_injective (e i) (H t v) (e i).injective).trans_lt
        ((hH t v).trans_lt ((Order.lt_succ θ).trans (ha i)))) Subtype.val
    exact ⟨y,fun x hx => hy ⟨x,hx⟩⟩
  choose F hF using hb
  obtain ⟨r,c,hr',h,hv'⟩ := hv (fun t v => k '' H t v)
    (fun t v => mk_image_le.trans_lt (Order.lt_succ_iff.mpr (hH t v))) (fun t v _ => F t v)
  let B (t : Point δ) := H t (fun s => r s.val)
  have hm : Monotone B := by
    intro t u htu
    apply Set.preimage_mono
    apply pairHull_mono
    apply union_subset_union_right
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨s.val,lt_of_lt_of_le s.property htu⟩,rfl⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨w⟩ := point_nonempty hd
  refine ⟨c,r,⋃ t, B t,hr',fun x hx => mem_iUnion.mpr
    ⟨w,subset_pairHull _ _ (.inl (mem_image_of_mem Sum.inl hx))⟩,?_,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨s,hs'⟩ := mem_iUnion.mp hx
    obtain ⟨t,ht'⟩ := mem_iUnion.mp hy
    have h₁ : Sum.inl x ∈ P (max s t) (fun z => r z.val) := hm (le_max_left _ _) hs'
    have h₂ : Sum.inl y ∈ P (max s t) (fun z => r z.val) := hm (le_max_right _ _) ht'
    exact mem_iUnion.mpr ⟨max s t,pairHull_closed h₁ h₂⟩
  · intro x hx t
    obtain ⟨s,hs'⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu⟩ := exists_gt (max s t)
    have h₁ : Sum.inl x ∈ P u (fun z => r z.val) := hm ((le_max_left _ _).trans hu.le) hs'
    have h₂ : Sum.inr (r t) ∈ P u (fun z => r z.val) :=
      subset_pairHull _ _ (.inr ⟨⟨t,(le_max_right _ _).trans_lt hu⟩,rfl⟩)
    exact mem_iUnion.mpr ⟨u,pairHull_closed h₁ h₂⟩
  · intro i x hx
    obtain ⟨t,ht'⟩ := mem_iUnion.mp hx
    obtain ⟨u,hu⟩ := exists_gt t
    exact (hF t _ i x ht').trans ((h t u hu i).trans ((hr' i).lt u))
  intro T hT ht'
  choose p hp using fun x : T => mem_iUnion.mp (hT x.property)
  obtain ⟨t,ht''⟩ := strict_bound hd (Order.lt_succ_iff.mpr ht') p
  obtain ⟨v,hv'',he⟩ := hv' t
  exact ⟨v,hv'',fun x hx => he _ (mem_image_of_mem k
    (hm (ht'' ⟨x,hx⟩).le (hp ⟨x,hx⟩)))⟩

/-- Recover one block of size κ⁺ for each target of size θ. The
auxiliary hull is thinned *before* its small set of coordinates is read. -/
theorem AdaptiveCuts.cover [Nonempty I] (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ)
    (hi : #I ≤ κ) (ha : ∀ i, Order.succ θ < a i)
    (hx : κ < μ) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < μ → Order.succ ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ #V ∧ (∀ C ∈ P, #C ≤ Order.succ κ) ∧
      ∀ S : Set (Point μ), #S ≤ θ → ∃ C ∈ P, S ⊆ C := by
  classical
  let δ := Order.succ θ
  have hd : δ.IsRegular := isRegular_succ ht
  have hu : ℵ₀ < δ := ht.trans_lt (Order.lt_succ _)
  obtain ⟨e₀,he₀⟩ := initial_chart (Order.succ_le_iff.mpr hx)
  choose e he using fun i => initial_chart (hb i)
  obtain ⟨f,g,hfg⟩ := descending_codes μ
  have path (i) (q : Point (a i)) : ∃ w : Point δ → Point (a i),
      (∃ r : Point δ → Point (a i), ContinuousCut r q) → ContinuousCut w q := by
    by_cases h : ∃ r : Point δ → Point (a i), ContinuousCut r q
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => q,fun he => (h he).elim⟩
  choose w hw using path
  let N (v : Section a) := pairHull g (range e₀ ∪ ⋃ i, range fun t => e i (w i (v i) t))
  have hk' := (ht.trans hk).trans (Order.le_succ _)
  refine ⟨range (fun v : V => N v.val),mk_range_le,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    apply pairHull_size hk'
    exact (mk_union_le _ _).trans ((add_le_add (mk_range_le.trans_eq (mk_ord_toType _))
      (union_size hk' (hi.trans (Order.le_succ _))
        (fun _ => mk_range_le.trans ((mk_ord_toType _).trans_le (Order.succ_le_succ hk))))).trans_eq
          (add_eq_self hk'))
  have hcoord (x : Point μ) : ∃ i, Order.succ κ ≤ #(Iio x) → a i = Order.succ #(Iio x) := by
    by_cases h : Order.succ κ ≤ #(Iio x)
    · obtain ⟨i,he'⟩ := hall _ h (initial_small x)
      exact ⟨i,fun _ => he'⟩
    exact ⟨Classical.arbitrary I,fun hx => (h hx).elim⟩
  choose k hcoord' using hcoord
  intro S hs
  obtain ⟨c,r,M,hcut,hS,hM,hmem,hlo,hread⟩ := hv.capture hr ht ha
    (fun i => (e i).toEmbedding) f k S hs
  have common (x : Point μ) : ∃ y, x ∈ M → y ∈ M ∧ (Order.succ κ ≤ #(Iio x) →
      x < y ∧ #(Iio y) ≤ #(Iio x) ∧ ∀ v : Section a, v (k x) = c (k x) → y ∈ N v) := by
    by_cases h : x ∈ M ∧ Order.succ κ ≤ #(Iio x)
    · have hidx := hcoord' x h.2
      have ht' : #(Iio x) < a (k x) := (Order.lt_succ _).trans_eq hidx.symm
      obtain ⟨z,hz⟩ := (he (k x) x).mpr ht'
      have hz' : e (k x) z ∈ M := hz.symm ▸ h.1
      obtain ⟨t,u,hlt,heq⟩ := (hcut (k x)).common hd hu
        (hw (k x) _ ⟨_,hcut (k x)⟩) (hlo (k x) z hz')
      refine ⟨e (k x) (r t (k x)),fun _ => ⟨hmem x h.1 t,fun _ =>
        ⟨hz.symm.trans_lt ((e (k x)).strictMono hlt),?_,?_⟩⟩⟩
      · exact Order.lt_succ_iff.mp (((he (k x) _).mp (mem_range_self _)).trans_eq hidx)
      intro v hv'
      rw [heq,← hv']
      exact subset_pairHull _ _ (.inr (mem_iUnion.mpr ⟨k x,mem_range_self u⟩))
    exact ⟨x,fun hx => ⟨hx,fun ht' => (h ⟨hx,ht'⟩).elim⟩⟩
  choose y hy using common
  let step (u x : Point μ) := if x < u then f u x else y x
  let T := pairHull step S
  have hT : T ⊆ M := by
    intro x hx
    apply hx M hS
    intro z hz u h'
    unfold step
    split
    · exact hM _ hz _ h'
    exact (hy _ h').1
  obtain ⟨v,hv',hev⟩ := hread T hT (pairHull_size ht hs _)
  refine ⟨N v,mem_range_self (⟨v,hv'⟩ : V),(subset_pairHull _ _).trans
    (hull_comparison (f := step) (g := g) (δ := Order.succ κ) ?_
      (fun _ h _ h' => pairHull_closed h h') (fun _ h _ h' => pairHull_closed h h')
      (fun x hx => subset_pairHull _ _ (.inl ((he₀ x).mpr hx))) ?_)⟩
  · intro z x hx
    simpa only [step,if_pos hx] using hfg z x hx
  intro x hx hkx
  obtain ⟨hxy,hsize,hn⟩ := (hy x (hT hx)).2 hkx
  have hstep : step x x ∈ T := pairHull_closed hx hx
  exact ⟨y x,⟨by simpa only [step,lt_self_iff_false,if_false] using hstep,
    hn v (hev _ hx)⟩,hxy,hsize⟩

/-- Refining the enclosing block needs κ⁺, not a product of the
number of histories with the number of subsets of I. -/
theorem AdaptiveCuts.single_cover [Nonempty I] (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ)
    (hi : #I ≤ κ) (ha : ∀ i, Order.succ θ < a i)
    (hx : κ < #X) (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a)
    {L : Cardinal.{u}} (hle : #V ≤ L) (hL : κ < L) :
    CoverBound X κ θ 2 L := by
  obtain ⟨P,hP,hb',h⟩ := hv.cover hr ht hk hi ha hx hb hall
  suffices CoverBound (Point #X) κ θ 2 L from this.pullback (mk_ord_toType #X).ge
  have hk' := ht.trans hk
  refine blocks_refine (hk'.trans hL.le) (hP.trans hle) h ?_
  intro C hC
  obtain ⟨R,hr',hd,he⟩ := successor_blocks hk' C (hb' _ hC)
  exact ⟨R,hr'.trans (Order.succ_le_iff.mpr hL),hd,fun S hs hS => he S hs (hS.trans hk)⟩

/-- Abraham–Magidor, Theorem 5.14 and Exercise 5.17(1), in one
form. θ can be any infinite target size up to κ. No assumption on
cf |X| is needed, and the supremum need not be attained. -/
theorem small_support_cover (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsLUB {ν | ∃ S : Set I, #S ≤ θ ∧ OnSupport a S ν} (covSize X κ θ 2) := by
  have h := covSize_spec (X := X) hk one_lt_two
  constructor
  · rintro ν ⟨S,hS,hw⟩
    have hs : S.Nonempty := by
      obtain ⟨U,_,hu,_⟩ := hw
      exact nonempty_iff_ne_empty.mpr (fun he => hu (he.symm ▸ U.empty_small))
    letI : Nonempty S := hs.to_subtype
    exact ((possible_restrict_iff hr S).mpr hw).le_pointwise.trans (h.1.pointwise_le
      (fun i => hr i.val) hS (fun i => ha i.val) (fun i => hb i.val))
  intro L hL
  obtain ⟨j,hj⟩ := hall _ le_rfl hx
  letI : Nonempty I := ⟨j⟩
  have hp (i) := hi.trans_lt (ha i)
  rcases hk.eq_or_lt with rfl | hθ
  · rw [small_interval_cover ht hx hr hi ha hb hall]
    obtain ⟨_,U,hu,hf⟩ := (pointwise_maximum hr hp).1
    exact hL ⟨univ,by simpa using hi,⟨U,hu,hu.isProper,hf⟩⟩
  have hj' : a j ≤ L := by
    apply hL
    refine ⟨{j},by simpa using (one_lt_aleph0.le.trans ht),?_⟩
    exact (possible_restrict_iff hr {j}).mp
      (possible_coordinate (fun i : ↥({j} : Set I) => a i.val) (fun i => hr i.val) ⟨j,mem_singleton _⟩)
  have hl := (ha j).trans_le hj'
  have ha' (i) := (Order.succ_le_iff.mpr hθ).trans_lt (ha i)
  obtain ⟨V,hV,hv⟩ := adaptive_characteristic_cover hr hp (isRegular_succ ht)
    (ht.trans_lt (Order.lt_succ _)) ha' ((ht.trans hθ.le).trans hl.le)
    (fun S hS ν hw => hL ⟨S,Order.lt_succ_iff.mp hS,hw⟩)
  exact h.2 (hv.single_cover hr ht hθ.le hi ha' ((Order.lt_succ _).trans hx) hb hall hV hl)

/-- Exact support size: enlarge the support of an arbitrary witness. -/
theorem small_support_cover_exact (ht : ℵ₀ ≤ θ) (hk : θ ≤ κ)
    (hle : θ ≤ #I) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i ≤ #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsLUB {ν | ∃ S : Set I, #S = θ ∧ OnSupport a S ν} (covSize X κ θ 2) := by
  have h := small_support_cover ht hk hx hr hi ha hb hall
  refine ⟨?_,?_⟩
  · rintro ν ⟨S,hS,hw⟩
    exact h.1 ⟨S,hS.le,hw⟩
  intro L hL
  apply h.2
  rintro ν ⟨S,hS,hw⟩
  obtain ⟨e⟩ := (show Nonempty (Point θ ↪ I) from (mk_ord_toType _).trans_le hle)
  have he : #(range e) = θ := (mk_range_eq e e.injective).trans (mk_ord_toType _)
  exact hL ⟨S ∪ range e,le_antisymm ((mk_union_le _ _).trans
    ((add_le_add hS he.le).trans_eq (add_eq_self ht)))
    (he.ge.trans (mk_le_mk_of_subset subset_union_right)),hw.mono subset_union_left⟩

/-- Theorem 5.14 with supports of size exactly the cofinality.
The interval hypotheses already make that many indices available. -/
theorem small_support_cover_cof (hm : (#X).IsSingular) (hx : Order.succ κ < #X)
    (hr : ∀ i, (a i).IsRegular) (hi : #I ≤ κ) (ha : ∀ i, κ < a i)
    (hb : ∀ i, a i < #X)
    (hall : ∀ ν, Order.succ κ ≤ ν → ν < #X → Order.succ ν ∈ range a) :
    IsLUB {ν | ∃ S : Set I, #S = (#X).ord.cof ∧ OnSupport a S ν}
      (covSize X κ (#X).ord.cof 2) := by
  have hh := interval_cof_le_index hx hb hall
  exact small_support_cover_exact (isRegular_cof (isSuccLimit_ord hm.1)).aleph0_le
    (hh.trans hi) hh hx hr hi ha (fun i => (hb i).le) hall

end InfinitaryCombinatorics.PCF
