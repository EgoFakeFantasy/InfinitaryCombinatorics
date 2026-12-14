import InfinitaryCombinatorics.PCF.LocalHullComparison
import InfinitaryCombinatorics.PCF.RankedLinks

/-!
# Single-block covering from sparse characteristic data

Combine the shared-coordinate argument in Shelah, Sh:430, Claim
1.1 with the adaptive cut reading in Abraham–Magidor, §5.  The
coordinate set need not be small or progressive. A code only
generates paths at keys that have already entered its own hull.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {V : Set (Section a)}
  {μ θ L : Cardinal.{u}}

/-- Given cuts readable on supports of size θ, at most one θ⁺-sized
block per code suffices. The full set of labels can have size μ.
Only regular cardinals strictly above θ⁺ through μ need occur. -/
theorem AdaptiveCuts.sparse_blocks [Nonempty I] (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ #V ∧ (∀ C ∈ P, #C ≤ Order.succ θ) ∧
      ∀ S : Set (Point μ), #S ≤ θ → ∃ C ∈ P, S ⊆ C := by
  classical
  let δ := Order.succ θ
  let Y := Point (Order.succ μ)
  have hd : δ.IsRegular := isRegular_succ ht
  have hu : ℵ₀ < δ := ht.trans_lt (Order.lt_succ _)
  let b : Y := Ordinal.ToType.mk ⟨μ.ord,ord_lt_ord.mpr (Order.lt_succ _)⟩
  obtain ⟨d,hd'⟩ := initial_chart (Order.le_succ μ)
  have hdb (x : Point μ) : d x < b := by
    have hs := (hd' _).mp (mem_range_self x)
    rw [predecessor_size,← lt_ord] at hs
    exact Ordinal.ToType.mk.symm.lt_iff_lt.mp (by
      simp only [b,OrderIso.symm_apply_apply]; exact hs)
  obtain ⟨d₀,h₀⟩ := initial_chart ((Order.succ_le_iff.mpr hx).trans (Order.le_succ μ))
  choose e he using fun i => initial_chart ((hb i).trans (Order.le_succ μ))
  obtain ⟨h,hh⟩ := cofinalTable_exists (Order.succ μ)
  have key (y : Y) : ∃ i, cofAnchor y = y → δ < #(Iio y) → a i = #(Iio y) := by
    by_cases hy : cofAnchor y = y ∧ δ < #(Iio y)
    · obtain ⟨i,hi⟩ := hall _ (cofAnchor_regular hy.1 (hu.trans hy.2).le)
        hy.2 (Order.lt_succ_iff.mp (initial_small y))
      exact ⟨i,fun _ _ => hi⟩
    exact ⟨Classical.arbitrary I,fun h h' => (hy ⟨h,h'⟩).elim⟩
  choose k hk using key
  have path (i) (q : Point (a i)) : ∃ w : Point δ → Point (a i),
      (∃ r : Point δ → Point (a i), ContinuousCut r q) → ContinuousCut w q := by
    by_cases h : ∃ r : Point δ → Point (a i), ContinuousCut r q
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => q,fun he => (h he).elim⟩
  choose w hw using path
  let W (v : Section a) (y x : Y) : Set Y :=
    insert (h y x) (range fun t => e (k y) (w (k y) (v (k y)) t))
  have hw' (v y x) : #(W v y x) ≤ δ := by
    exact mk_insert_le.trans ((add_le_add
      (mk_range_le.trans_eq (mk_ord_toType _)) (one_lt_aleph0.trans hu).le).trans_eq
        (add_eq_self hu.le))
  have hb' : #(insert b (range d₀) : Set Y) ≤ δ :=
    mk_insert_le.trans ((add_le_add (mk_range_le.trans_eq (mk_ord_toType _))
      (one_lt_aleph0.trans hu).le).trans_eq (add_eq_self hu.le))
  choose N hN hsize hclosed using fun v => small_binary_closure hu.le hb' (W v) (hw' v)
  let C (v : V) : Set (Point μ) := d ⁻¹' N v.val
  refine ⟨range C,mk_range_le,forall_mem_range.mpr (fun v =>
    (mk_preimage_of_injective _ _ d.injective).trans (hsize _)),fun S hs => ?_⟩
  let U := insert b (d '' S)
  have hU : #U ≤ θ := mk_insert_le.trans
    ((add_le_add (mk_image_le.trans hs) (one_lt_aleph0.le.trans ht)).trans_eq (add_eq_self ht))
  obtain ⟨c,r,M,hcut,hS,hM,hmem,hlo,hread⟩ := hv.capture hr ht ha
    (fun i => (e i).toEmbedding) h k U hU

  have common (y x : Y) : ∃ z, y ∈ M → x ∈ M → cofAnchor y = y →
      δ < #(Iio y) → x < y → z ∈ M ∧ x ≤ z ∧ z < y ∧
      ∀ v : Section a, y ∈ N v → v (k y) = c (k y) → z ∈ N v := by
    by_cases hy : y ∈ M ∧ x ∈ M ∧ cofAnchor y = y ∧ δ < #(Iio y) ∧ x < y
    · obtain ⟨hym,hxm,hy,ht,hxy⟩ := hy
      have heq : a (k y) = Order.cof (Iio y) :=
        (hk y hy ht).trans (by rw [← cofAnchor_card,hy])
      have hxy' : #(Iio x) < a (k y) :=
        ((cofAnchor_lt_iff y x).mp (hxy.trans_eq hy.symm)).trans_eq heq.symm
      obtain ⟨z,hz⟩ := (he (k y) x).mpr hxy'
      have hz' : e (k y) z ∈ M := hz.symm ▸ hxm
      obtain ⟨t,u,hl,hwc⟩ := (hcut (k y)).common hd hu
        (hw (k y) _ ⟨_,hcut (k y)⟩) (hlo (k y) z hz')
      refine ⟨e (k y) (r t (k y)),fun _ _ _ _ _ => ⟨hmem y hym t,
        (hz.symm.trans_lt ((e (k y)).strictMono hl)).le,?_,?_⟩⟩
      · exact ((cofAnchor_lt_iff y _).mpr (((he (k y) _).mp
          (mem_range_self _)).trans_eq heq)).trans_eq hy
      intro v hv' hvk
      rw [hwc,← hvk]
      exact hclosed v y hv' y hv' (Or.inr (mem_range_self u))
    exact ⟨x,fun a b c d e => (hy ⟨a,b,c,d,e⟩).elim⟩
  choose z hz using common
  let W' (y x : Y) : Set Y := {h y x,z y x}
  have hW' (y x) : #(W' y x) ≤ θ :=
    (le_aleph0_iff_set_countable.mpr ((countable_singleton _).insert _)).trans ht
  obtain ⟨H,hH,hhsize,hcl⟩ := small_binary_closure ht hU W' hW'
  let T := H ∩ M
  have hT : U ⊆ T := subset_inter hH hS
  obtain ⟨v,hv',hev⟩ := hread T inter_subset_right
    ((mk_le_mk_of_subset inter_subset_left).trans hhsize)
  have hsub : ∀ x ∈ T, x < b → x ∈ N v := by
    refine hh.compare (δ := δ) (M := T) ?_ ?_ ?_ ?_ b
      ⟨hT (mem_insert _ _),hN v (mem_insert _ _)⟩
    · intro y hy x hx
      exact ⟨hcl y hy.1 x hx.1 (mem_insert _ _),hM y hy.2 x hx.2⟩
    · exact fun y hy x hx => hclosed v y hy x hx (mem_insert _ _)
    · exact fun x hx => hN v (.inr ((h₀ _).mpr hx))
    intro y hy he hy' x hx hxy
    obtain ⟨hm,hl,hu',hn⟩ := hz y x hy.1.2 hx.2 he hy' hxy
    exact ⟨_,⟨⟨hcl y hy.1.1 x hx.1 (by simp [W']),hm⟩,hn v hy.2 (hev y hy.1)⟩,hl,hu'⟩
  exact ⟨C ⟨v,hv'⟩,mem_range_self _,fun x hx =>
    hsub _ (hT (Or.inr (mem_image_of_mem d hx))) (hdb x)⟩

/-- The size loss from θ to θ⁺ in building a characteristic hull
is removed by a filtration by θ-sized initial segments. -/
theorem AdaptiveCuts.sparse_cover [Nonempty I] (hv : AdaptiveCuts a (Order.succ θ) V)
    (hr : ∀ i, (a i).IsRegular) (ht : ℵ₀ ≤ θ) (hx : θ < μ)
    (ha : ∀ i, Order.succ θ < a i) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, ν.IsRegular → Order.succ θ < ν → ν ≤ μ → ν ∈ range a)
    (hV : #V ≤ L) (hL : θ < L) : CoverBound (Point μ) θ θ 2 L := by
  obtain ⟨P,hP,hB,h⟩ := hv.sparse_blocks hr ht hx ha hb hall
  refine blocks_refine (ht.trans hL.le) (hP.trans hV) h ?_
  intro C hc
  obtain ⟨R,hr',hd,he⟩ := successor_blocks ht C (hB _ hc)
  exact ⟨R,hr'.trans (Order.succ_le_iff.mpr hL),hd,he⟩

end InfinitaryCombinatorics.PCF
