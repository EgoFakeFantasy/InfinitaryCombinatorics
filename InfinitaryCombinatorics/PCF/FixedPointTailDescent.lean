import InfinitaryCombinatorics.PCF.FixedPointBands
import InfinitaryCombinatorics.PCF.CharacteristicCover

/-!
# Discharging the high-cofinality obstruction

Shelah, *Cardinal Arithmetic*, Ch. IX, Claim 1.6. The finite spectral
descent is the existing `AmpleCuts` API. Its terminal section must be
selected from a family fixed before the counterexample is chosen.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I J : Type u} {a : I → Cardinal.{u}} {μ k : Cardinal.{u}}

/-- A point in an ordinal induces its cardinal, without resizing the
set of all cardinals. -/
private noncomputable def pointCard (x : Point k) : Cardinal.{u} :=
  (Ordinal.ToType.mk.symm x).val.card

private theorem pointCard_lt (x : Point k) : pointCard x < k :=
  lt_ord.mp (Ordinal.ToType.mk.symm x).property

private theorem pointCard_mono : Monotone (pointCard (k := k)) :=
  fun _ _ h => Ordinal.card_le_card (Ordinal.ToType.mk.symm.monotone h)

private noncomputable def cardinalPoint {ζ : Cardinal.{u}} (h : ζ < k) : Point k :=
  Ordinal.ToType.mk ⟨ζ.ord,ord_lt_ord.mpr h⟩

@[simp] private theorem pointCard_cardinalPoint {ζ : Cardinal.{u}} (h : ζ < k) :
    pointCard (cardinalPoint h) = ζ := by
  simp only [pointCard,cardinalPoint,OrderIso.symm_apply_apply,card_ord]

private theorem cardinal_guide (hk : Order.IsSuccLimit k) :
    ∃ g : Point k.ord.cof → Cardinal.{u}, (∀ t, g t < k) ∧
      ∀ ξ < k, ∃ t, ξ < g t := by
  obtain ⟨A,hA,hc⟩ := Order.exists_cof_eq (Point k)
  have hh : #A = #(Point k.ord.cof) :=
    hc.trans ((Ordinal.cof_toType _).trans (mk_ord_toType _).symm)
  obtain ⟨e⟩ := Cardinal.eq.mp hh.symm
  refine ⟨fun t => pointCard (e t).val,fun t => pointCard_lt (e t).val,?_⟩
  intro ξ hξ
  obtain ⟨x,hx,hle⟩ := hA (cardinalPoint (hk.succ_lt hξ))
  obtain ⟨t,he⟩ := e.surjective ⟨x,hx⟩
  have his := pointCard_mono hle
  rw [pointCard_cardinalPoint] at his
  exact ⟨t,by simpa only [he] using (Order.lt_succ ξ).trans_le his⟩

private theorem high_cardinal_ladder (hk : Order.IsSuccLimit k) (hu : ℵ₁ < k) :
    ∃ p : Point k.ord.cof → Cardinal.{u}, StrictMono p ∧ ContinuousBelow p ∧
      (∀ t, ℵ₁ < p t ∧ p t < k) ∧ ∀ ξ < k, ∃ t, ξ < p t := by
  classical
  obtain ⟨g,hg,hgc⟩ := cardinal_guide hk
  let T := Point k.ord.cof
  let X := {ζ : Cardinal.{u} // ℵ₁ < ζ ∧ ζ < k}
  let good (t : T) (v : ∀ s < t, X) (ξ : Cardinal.{u}) :=
    ξ ∈ Ioo ℵ₁ k ∧ ∀ s : Iio t, max (v s.val s.property).val (g s.val) < ξ
  have step (t : T) (v : ∀ s < t, X) :
      ∃ q, good t v q ∧ ∀ ξ, good t v ξ → q ≤ ξ := by
    have bad : (⨆ s : Iio t, max (v s.val s.property).val (g s.val)) < k :=
      iSup_lt_of_lt_cof_ord (initial_small t)
        (fun s => max_lt (v s.val s.property).property.2 (hg s.val))
    let z := Order.succ (max ℵ₁ (⨆ s : Iio t, max (v s.val s.property).val (g s.val)))
    have hz : good t v z := by
      refine ⟨⟨(le_max_left _ _).trans_lt (Order.lt_succ _),
        hk.succ_lt (max_lt hu bad)⟩,fun s => ?_⟩
      exact ((le_ciSup Cardinal.bddAbove_of_small s).trans
        (le_max_right ℵ₁ _)).trans_lt (Order.lt_succ _)
    obtain ⟨q,hq,hmin⟩ := Cardinal.lt_wf.has_min {ξ | good t v ξ} ⟨z,hz⟩
    exact ⟨q,hq,fun ξ hξ => le_of_not_gt (hmin ξ hξ)⟩
  let next (t : T) (w : ∀ s < t, X) : X := ⟨(step t w).choose,(step t w).choose_spec.1.1⟩
  let seq : T → X := wellFounded_lt.fix next
  let p : T → Cardinal.{u} := fun t => (seq t).val
  have spec (t : T) : good t (fun s _ => seq s) (p t) ∧
      ∀ ξ, good t (fun s _ => seq s) ξ → p t ≤ ξ := by
    have he : seq t = next t (fun s _ => seq s) := WellFounded.fix_eq _ _ _
    simpa only [p,he,next] using (step t (fun s _ => seq s)).choose_spec
  have grow (s t : T) (hst : s < t) : max (p s) (g s) < p t :=
    (spec t).1.2 ⟨s,hst⟩
  have hp : StrictMono p := fun s t hst => (le_max_left _ _).trans_lt (grow s t hst)
  refine ⟨p,hp,?_,fun t => (seq t).property,?_⟩
  · intro t ht ξ hξ
    by_contra! hn
    obtain ⟨s,hs⟩ := ht.nonempty_Iio
    have hu' : ℵ₁ < ξ := (seq s).property.1.trans_le (hn s hs)
    have hg' : good t (fun s _ => seq s) ξ := by
      refine ⟨⟨hu',hξ.trans (seq t).property.2⟩,fun s => ?_⟩
      obtain ⟨r,hrt,hsr⟩ := ht.lt_iff_exists_lt.mp s.property
      exact (grow _ _ hsr).trans_le (hn _ hrt)
    exact hξ.not_ge ((spec t).2 _ hg')
  · intro ξ hξ
    obtain ⟨t,ht⟩ := hgc _ hξ
    letI := Cardinal.noMaxOrder (isRegular_cof (isSuccLimit_ord
      (aleph0_lt_aleph_one.le.trans hu.le))).aleph0_le
    obtain ⟨s,hs⟩ := exists_gt t
    exact ⟨s,ht.trans ((le_max_right _ _).trans_lt (grow _ _ hs))⟩

private theorem succLimit_of_cof_Iio_aleph_one {δ : Cardinal.{u}} {z : Point δ}
    (h : Order.cof (Iio z) = ℵ₁) : Order.IsSuccLimit z := by
  have he : Nonempty (Iio z) := by
    by_contra! hn
    exact (aleph0_pos.trans aleph0_lt_aleph_one).ne'
      (h.symm.trans (Order.cof_eq_zero_iff.mpr hn))
  apply isSuccLimit_of_mem_strictLimitPoints_univ
  refine ⟨⟨he.some.val,he.some.property⟩,fun x hx => ?_⟩
  by_contra hn
  have ht : IsCofinal ({(⟨x,hx⟩ : Iio z)} : Set (Iio z)) := by
    intro w
    refine ⟨_,mem_singleton _,?_⟩
    by_contra! hw
    exact hn ⟨w.val,mem_univ _,hw,w.property⟩
  exact (one_lt_aleph0.trans aleph0_lt_aleph_one).not_ge
    (h.symm.trans_le ((Order.cof_le ht).trans_eq (mk_singleton _)))

/-- Every countable family of high-cofinality limit rows admits
some cutoffs with one tail family. The cutoffs are chosen before
the support, even though the proof uses an adaptive section. -/
theorem ShelahStrong.high_tail_bands (h : ShelahStrong.{u}) (hm : ℵ₁ < μ)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, ℵ₁ < a i)
    (hJ : #J ≤ ℵ₀) (k : J → Cardinal.{u})
    (hk : ∀ j, Order.IsSuccLimit (k j) ∧ ℵ₁ < (k j).ord.cof ∧ k j < μ) :
    ∃ b : J → Cardinal.{u}, (∀ j, b j < k j) ∧
      CountableTailOn a μ (labelBands a b k) := by
  classical
  by_cases he : Nonempty J
  · letI : Nonempty J := he
    let l (j : J) := (k j).ord.cof
    have hl j : ℵ₁ < l j := (hk j).2.1
    have hkl j : ℵ₁ < k j := (hl j).trans_le (Ordinal.cof_ord_le _)
    have hlr j : (l j).IsRegular := isRegular_cof
      (isSuccLimit_ord (aleph0_lt_aleph_one.le.trans (hkl j).le))
    have hlm j : l j ≤ μ := (Ordinal.cof_ord_le _).trans (hk j).2.2.le
    choose H hH hcont hval hcof using fun j => high_cardinal_ladder (hk j).1 (hkl j)
    obtain ⟨V,hV,hample⟩ := characteristic_cover hlr isRegular_aleph_one
      aleph0_lt_aleph_one (hJ.trans_lt aleph0_lt_aleph_one) hl
    have hVle : #V ≤ Order.succ μ := hV.trans_le
      (h.possible_le_succ hlr (fun j => hJ.trans_lt (aleph0_lt_aleph_one.trans (hl j))) hlm
        (pointwise_maximum hlr (fun j => hJ.trans_lt (aleph0_lt_aleph_one.trans (hl j)))).1)
    let W := {c ∈ V | ∀ j, Order.cof (Iio (c j)) = ℵ₁}
    let K (c : W) (j : J) := H j (c.val j)
    have hresolve (c : W) := h.countable_tail_bands hm hr ha hJ (K c) (fun j =>
      ⟨(hval j (c.val j)).1,(hval j (c.val j)).2.trans (hk j).2.2,
        ((hcont j).cof_eq_at (hH j) (succLimit_of_cof_Iio_aleph_one (c.property.2 j))).trans
          (c.property.2 j)⟩)
    choose b hb F hF hdom using hresolve
    let D : Set (Section a) := ⋃ c : W, F c
    have hD : #D ≤ Order.succ μ := union_size (aleph0_lt_aleph_one.le.trans
      (hm.le.trans (Order.le_succ _))) ((mk_le_mk_of_subset (show W ⊆ V from fun _ x => x.1)).trans hVle) hF
    by_contra! hn
    have bad (r : Section l) := CountableTailOn.bad
      (hn (fun j => H j (r j)) (fun j => (hval j (r j)).2)) hD
    choose A hA hAs g hg using bad
    have step (r : Section l) (j : J) : ∃ x : Point (l j),
        ∀ i ∈ A r, a i < k j → a i < H j x := by
      let T := {i ∈ A r | a i < k j}
      choose p hp using fun i : T => hcof j _ i.property.2
      obtain ⟨x,hx⟩ := strict_bound (hlr j) (((mk_le_mk_of_subset
        (show T ⊆ A r from fun _ v => v.1)).trans (hAs r)).trans_lt
          (aleph0_lt_aleph_one.trans (hl j))) p
      exact ⟨x,fun i hi ht => (hp ⟨i,hi,ht⟩).trans ((hH j) (hx ⟨i,hi,ht⟩))⟩
    choose E hE using step
    obtain ⟨r,c,hc,hcut,hclosed⟩ := hample (fun _ _ => E)
    let w : W := ⟨c,hc,fun j => (hcut j).cof isRegular_aleph_one⟩
    have below (j : J) : ∃ x : Iio (c j), b w j < H j x.val := by
      obtain ⟨s,hs,he⟩ := (hcont j) _ (succLimit_of_cof_Iio_aleph_one (w.property.2 j))
        _ (hb w j)
      exact ⟨⟨s,hs⟩,he⟩
    choose p hp using below
    obtain ⟨t,ht⟩ := ContinuousCut.catch_below isRegular_aleph_one
      (hJ.trans_lt aleph0_lt_aleph_one) hcut (fun j => (p j).val)
    letI := Cardinal.noMaxOrder isRegular_aleph_one.aleph0_le
    obtain ⟨u,hu⟩ := exists_gt t
    have sub : A (r t) ⊆ labelBands a (b w) (K w) := by
      intro i hi
      obtain ⟨j,hlo,hhi⟩ := hA (r t) hi
      refine ⟨j,(hp j).le.trans (((hH j) (ht t le_rfl j (p j).property)).le.trans hlo),?_⟩
      exact (hE (r t) j i hi hhi).trans
        (((hH j) (hclosed t u hu j)).trans ((hH j) ((hcut j).lt u)))
    obtain ⟨f,hf,ξ,hξ,hd⟩ := hdom w _ sub (hAs (r t)) (g (r t))
    obtain ⟨i,hi,hgt,hlt⟩ := hg (r t) f (mem_iUnion.mpr ⟨w,hf⟩) ξ hξ
    exact hlt.not_gt (hd i hi hgt)
  · letI : IsEmpty J := not_nonempty_iff.mp he
    let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
    refine ⟨isEmptyElim,fun j => isEmptyElim j, ⟨{z},?_,?_⟩⟩
    · rw [mk_singleton]
      exact one_lt_aleph0.le.trans (aleph0_lt_aleph_one.le.trans (hm.le.trans (Order.le_succ _)))
    · refine fun S hS _ _ => ⟨z,mem_singleton _,0,aleph0_pos.trans
        (aleph0_lt_aleph_one.trans hm),fun i hi _ => ?_⟩
      obtain ⟨j,_,_⟩ := hS hi
      exact isEmptyElim j

end InfinitaryCombinatorics.PCF
