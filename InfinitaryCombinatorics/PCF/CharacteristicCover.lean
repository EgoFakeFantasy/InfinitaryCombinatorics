import InfinitaryCombinatorics.PCF.ClosedSmooth
import InfinitaryCombinatorics.PCF.PointwiseCover
import InfinitaryCombinatorics.PCF.Covering

/-!
# Coding continuous characteristic functions by finite suprema

A product version of Abraham–Magidor, *Cardinal Arithmetic*, §§5.5–5.9.
Rather than forming an elementary substructure, we allow the input to
request closure under an arbitrary operation on the *whole earlier history*.
A finite descent in spectral labels reads the resulting continuous cut.
Only the labels reachable by earlier comparisons cost space at a stage;
the whole spectrum need not be small relative to any factor.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z D : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {δ M : Cardinal.{u}}

/-- A family from which one can choose the final cut *after* the
closure requirement on initial segments has been specified. -/
def AmpleCuts (a : I → Cardinal.{u}) (δ : Cardinal.{u}) (V : Set (Section a)) : Prop :=
  ∀ F : ∀ t : Point δ, (Iio t → Section a) → Section a → Section a,
    ∃ (r : Point δ → Section a) (c : Section a), c ∈ V ∧
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      ∀ t u, t < u → ∀ i, F t (fun z => r z.val) (r t) i < r u i

/-- Supports obtained in finitely many comparison steps, using just
the rows in a given history. -/
def pairClosure (seed : Z) (step : Z → Y → Y → Z) (v : D → Y) : Set Z :=
  {z | ∀ U : Set Z, seed ∈ U →
    (∀ w ∈ U, ∀ s t : D, step w (v s) (v t) ∈ U) → z ∈ U}

theorem pairClosure_small (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (seed : Z) (step : Z → Y → Y → Z) {v : D → Y} (hi : #D < δ) :
    #(pairClosure seed step v) < δ := by
  let next (z : Z) := range (fun x : D × D => step z (v x.1) (v x.2))
  have hsize : #(D × D) < δ := by
    simp only [mk_prod,lift_id]
    exact mul_lt_of_lt hu.le hi hi
  obtain ⟨U,hU,h0,hc⟩ := close_small hd hu seed next
    (fun _ => mk_range_le.trans_lt hsize)
  refine (mk_le_mk_of_subset ?_).trans_lt hU
  exact fun _ h => h U h0 (fun w hw s t => hc w hw ⟨(s,t),rfl⟩)

theorem pairClosure_mono {seed : Z} {step : Z → Y → Y → Z}
    {v : D → Y} {w : X → Y} (h : range v ⊆ range w) :
    pairClosure seed step v ⊆ pairClosure seed step w := by
  intro z hz U h0 hc
  apply hz U h0
  intro x hx s t
  obtain ⟨i,hi⟩ := h (mem_range_self s)
  obtain ⟨j,hj⟩ := h (mem_range_self t)
  rw [← hi,← hj]
  exact hc x hx i j

theorem pairClosure_step {seed : Z} {step : Z → Y → Y → Z} {v : D → Y}
    {z : Z} (hz : z ∈ pairClosure seed step v) (s t : D) :
    step z (v s) (v t) ∈ pairClosure seed step v :=
  fun U h0 hc => hc _ (hz U h0 hc) s t

/-- The reading setup. At each nonempty support the selected label
drops on the set of failures of every sufficiently late comparison. -/
structure CutReading (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (p : Set I → X) (d : ∀ x, Point (b x) → Section a) : Prop where
  drops : ∃ rank : Section a → Section b, ∀ (S : Set I), S.Nonempty →
    ∀ (v : Section a) (t : Point (b (p S))), rank v (p S) < t →
        let T := S ∩ {i | d (p S) t i ≤ v i}
        T.Nonempty → b (p T) < b (p S)

variable {p : Set I → X} {d : ∀ x, Point (b x) → Section a}

/-- Only one scale per distinct label is needed: at a support of
maximum μ its complement to the μ-generator is already small. -/
theorem cutReading_exists [Nonempty X] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hk : ∀ μ, Possible a μ → μ ∈ range b) :
    ∃ p d, CutReading a b p d := by
  classical
  obtain ⟨B,hB⟩ := closed_generators_for hr hp b
  let J (x) := (belowIdeal a (b x)).localize (B x)
  have sc (x) : Nonempty (PointwiseStrictScale (frame a (J x)) (length (b x))) :=
    (carries_iff hr hp (hb x).1 _).mpr (hB x).1.small
  let s (x) := Classical.choice (sc x)
  have hs (S : Set I) : ∃ x, S.Nonempty →
      OnSupport a S (b x) ∧ (∀ μ, OnSupport a S μ → μ ≤ b x) := by
    by_cases hn : S.Nonempty
    · obtain ⟨μ,hw,hm,_⟩ := support_maximum hr hp hn
      obtain ⟨x,rfl⟩ := hk μ (((completeOn_aleph0_iff hr).mpr hw).completePossible.possible hr)
      exact ⟨x,fun _ => ⟨hw,hm⟩⟩
    exact ⟨Classical.arbitrary X,fun h => (hn h).elim⟩
  choose p hpeak using hs
  choose rank hRank using fun v : Section a => fun x => (s x).cofinal v
  let d (x) : Point (b x) → Section a := (s x).seq
  refine ⟨p,d,⟨rank,?_⟩⟩
  intro S hS v t ht T hT
  have hc : (belowIdeal a (Order.succ (b (p S)))).Small S :=
    (below_iff_onSupport hr).mpr fun _ hw => Order.lt_succ_iff.mpr ((hpeak S hS).2 _ hw)
  have he : (J (p S)).Eventually fun i => v i < d (p S) t i :=
    (J (p S)).eventually_mono ((J (p S)).eventually_and (hRank v (p S)) ((s (p S)).increasing ht))
      fun i h => (show v i ≤ d (p S) (rank v (p S)) i from h.1).trans_lt (lt_of_le_not_ge h.2.1 h.2.2)
  have hsm : (belowIdeal a (b (p S))).Small T := by
    apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small
      (((hB (p S)).1 S).mp hc) he)
    intro i hi
    exact or_iff_not_imp_left.mpr fun hn => ⟨not_lt.mpr hi.2,
      Classical.byContradiction fun hm => hn ⟨hi.1,hm⟩⟩
  exact (below_iff_onSupport hr).mp hsm _ (hpeak T hT).1

/-- The activated supports are closed under actual comparisons of two
stages. Every stage of an activated row, including earlier ones, is
bounded by the final cut. Unactivated rows need not be bounded there. -/
theorem reading_history (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (ha : ∀ i, δ < a i)
    (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (p : Set I → X) (d : ∀ x, Point (b x) → Section a) (rank : Section a → Section b)
    (F : ∀ t : Point δ, (Iio t → Section a) → Section a → Section a) :
    ∃ (r : Point δ → Section a) (w : Point δ → Section b) (c : Section a)
      (q : Section b) (A : Set (Set I)), (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      (∀ x, ContinuousCut (fun t => w t x) (q x)) ∧
      (∀ t u, t < u → ∀ i, F t (fun z => r z.val) (r t) i < r u i) ∧
      (∀ t u, t < u → ∀ x, rank (r t) x < w u x) ∧
      Set.univ ∈ A ∧ (∀ S ∈ A, ∀ t u, S ∩ {i | d (p S) (w u (p S)) i ≤ r t i} ∈ A) ∧
      ∀ S ∈ A, ∀ t i, d (p S) (w t (p S)) i < c i := by
  classical
  let g := Sum.elim a b
  let R (v : Section g) : Section a := fun i => v (.inl i)
  let W (v : Section g) : Section b := fun x => v (.inr x)
  let step (S : Set I) (v v' : Section g) :=
    S ∩ {i | d (p S) (W v' (p S)) i ≤ R v i}
  have hbound (t : Point δ) (z : Iio t → Section g) :
      ∃ y : Section a, ∀ S ∈ pairClosure Set.univ step z, ∀ u : Iio t, ∀ i,
        d (p S) (W (z u) (p S)) i < y i := by
    let P := pairClosure Set.univ step z
    have hn : #(P × Iio t) < δ := by
      simp only [mk_prod,lift_id]
      exact mul_lt_of_lt hu.le (pairClosure_small hd hu _ _ (initial_small t)) (initial_small t)
    obtain ⟨y,hy⟩ := section_bound hr (fun i => hn.trans (ha i))
      (fun m : P × Iio t => d (p m.1.val) (W (z m.2) (p m.1.val)))
    exact ⟨y,fun S hS u => hy (⟨S,hS⟩,u)⟩
  choose y hy using hbound
  let G (t : Point δ) (z : Iio t → Section g) (v : Section g) : Section g
    | .inl i => max (y t z i) (F t (fun m => R (z m)) (R v) i)
    | .inr x => rank (R v) x
  have hg (m) : (g m).IsRegular := by cases m with
    | inl i => exact hr i
    | inr x => exact hb x
  have hp (m) : δ < g m := by cases m with
    | inl i => exact ha i
    | inr x => exact hx x
  obtain ⟨v,e,he,hs⟩ := continuous_history hg hd hp G
  let A := pairClosure Set.univ step v
  refine ⟨fun t => R (v t),fun t => W (v t),R e,W e,A,fun i => he (.inl i),
    fun x => he (.inr x),fun t u h i => (le_max_right _ _).trans_lt (hs t u h (.inl i)),
    fun t u h x => hs t u h (.inr x),fun _ h0 _ => h0,
    fun _ hS t u => pairClosure_step hS t u,?_⟩
  let P (t : Point δ) := pairClosure Set.univ step (fun u : Iio t => v u.val)
  have mono {t u : Point δ} (h : t ≤ u) : P t ⊆ P u := by
    apply pairClosure_mono
    rintro _ ⟨m,rfl⟩
    exact ⟨⟨m.val,lt_of_lt_of_le m.property h⟩,rfl⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have sub : A ⊆ ⋃ t, P t := by
    intro S hS
    obtain ⟨x⟩ := point_nonempty hd
    apply hS
    · exact mem_iUnion.mpr ⟨x,fun _ h0 _ => h0⟩
    intro T hT j k
    obtain ⟨t,ht⟩ := mem_iUnion.mp hT
    obtain ⟨u,hu'⟩ := exists_gt (max t (max j k))
    have hm := mono ((le_max_left _ _).trans hu'.le) ht
    have hj := (le_max_right _ _).trans_lt hu'
    exact mem_iUnion.mpr ⟨u,pairClosure_step hm
      ⟨j,(le_max_left _ _).trans_lt hj⟩ ⟨k,(le_max_right _ _).trans_lt hj⟩⟩
  intro S hS t i
  obtain ⟨s,hs'⟩ := mem_iUnion.mp (sub hS)
  obtain ⟨u,hl⟩ := exists_gt (max s t)
  obtain ⟨w,hw⟩ := exists_gt u
  have htmp := hy u (fun z => v z.val) S (mono ((le_max_left _ _).trans hl.le) hs')
    ⟨t,(le_max_right _ _).trans_lt hl⟩ i
  exact htmp.trans ((le_max_left _ _).trans_lt
    ((hs u w hw (.inl i)).trans ((he (.inl i)).lt w)))

/-- A uniform finite codebook for cuts satisfying arbitrary prescribed
history requirements. `M` only bounds the number and lengths of the
rows, not the number of all subsets of the index set. -/
theorem CutReading.ample [Nonempty I] (hc : CutReading a b p d)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hi : #I < δ) (ha : ∀ i, δ < a i)
    (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (hm : ℵ₀ ≤ M) (hsize : #X ≤ M) (hle : ∀ x, b x ≤ M) :
    ∃ V : Set (Section a), #V ≤ M ∧ AmpleCuts a δ V := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨rank,hRank⟩ := hc.drops
  choose e he using fun x => tight_club_envelope hr hd hu hi ha (d x)
  let U := ⋃ x, range (e x)
  have hU : #U ≤ M := union_size hm hsize (fun x =>
    mk_range_le.trans ((mk_ord_toType _).trans_le (hle x)))
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let code (L : Finset U) : Section a := fun i =>
    if h : L.Nonempty then L.sup' h (fun v => v.val i) else z i
  have hf : #(Finset U) ≤ M := by
    apply (mk_le_of_surjective (f := List.toFinset) (fun s => ⟨s.toList,s.toList_toFinset⟩)).trans
    exact (mk_list_le_max _).trans (max_le hm hU)
  refine ⟨range code,mk_range_le.trans hf,fun F => ?_⟩
  obtain ⟨r,w,c,q,A,hcut,hq,hF,hR,h0,hstep,hbound⟩ :=
    reading_history hr hd hu ha hb hx p d rank F
  let read (S : Set I) : Prop :=
    ∃ L : Finset U, (∀ y ∈ L, ∀ i, y.val i ≤ c i) ∧
      ∀ i ∈ S, ∃ y ∈ L, y.val i = c i
  have rempty (S : Set I) (hn : ¬ S.Nonempty) : read S :=
    ⟨∅,by simp,fun i h => (hn ⟨i,h⟩).elim⟩
  have readAll (ν : Cardinal.{u}) : ∀ S ∈ A, b (p S) = ν → read S := by
    induction ν using Cardinal.lt_wf.induction with
    | h ν ih =>
      rintro S hS rfl
      by_cases hn : S.Nonempty
      · let x := p S
        let g : U := ⟨e x (q x),mem_iUnion.mpr ⟨x,mem_range_self _⟩⟩
        obtain ⟨⟨D,hD,hlo⟩,hup⟩ := he x _ _ (hq x)
        obtain ⟨t,ht⟩ := ContinuousCut.catch_below hd hi hcut g.val
        obtain ⟨s,hs⟩ := exists_gt t
        obtain ⟨u,hu',hsu⟩ := hD.isCofinal s
        have htu := hs.trans_le hsu
        let T := S ∩ {i | d x (w u x) i ≤ r t i}
        have hT : read T := by
          by_cases hm : T.Nonempty
          · exact ih _ (hRank S hn _ _ (hR _ _ htu x) hm) T (hstep S hS t u) rfl
          exact rempty T hm
        obtain ⟨L,hL,heq⟩ := hT
        have hg : ∀ i, g.val i ≤ c i := hup c (hbound S hS)
        refine ⟨insert g L,?_,?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | h
          · exact hg
          exact hL _ h
        intro i hi'
        by_cases hm : d x (w u x) i ≤ r t i
        · obtain ⟨y,hy,hy'⟩ := heq i ⟨hi',hm⟩
          exact ⟨y,Finset.mem_insert_of_mem hy,hy'⟩
        exact ⟨g,Finset.mem_insert_self _ _,le_antisymm (hg i) (le_of_not_gt fun lt =>
          hm ((hlo u hu' i).trans (ht t le_rfl i lt)).le)⟩
      exact rempty S hn
  obtain ⟨L,hL,heq⟩ := readAll _ _ h0 rfl
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨y,hy,_⟩ := heq i (mem_univ i)
  have hn : L.Nonempty := ⟨y,hy⟩
  refine ⟨r,c,⟨L,?_⟩,hcut,hF⟩
  funext j
  simp only [code,dif_pos hn]
  refine le_antisymm (Finset.sup'_le _ _ fun v hv => hL _ hv j) ?_
  obtain ⟨v,hv,hvj⟩ := heq j (mem_univ j)
  exact hvj.symm.trans_le (Finset.le_sup' (fun v => v.val j) hv)

theorem AmpleCuts.cofinal {V : Set (Section a)} (hv : AmpleCuts a δ V)
    (hd : δ.IsRegular) : IsCofinal V := by
  intro g
  obtain ⟨r,c,hc,hr,hF⟩ := hv (fun _ _ _ => g)
  obtain ⟨t⟩ := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨u,ht⟩ := exists_gt t
  exact ⟨c,hc,fun i => ((hF t u ht i).trans ((hr i).lt u)).le⟩

/-- The optimum size of a family of attainable cuts is the pointwise
cofinality. The bound is uniform over all history requirements. -/
theorem characteristic_cover [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i) :
    ∃ V : Set (Section a), #V = Order.cof (Section a) ∧ AmpleCuts a δ V := by
  classical
  have hp (i) := hi.trans (ha i)
  let μ := Order.cof (Section a)
  have hm : Possible a μ := (pointwise_maximum hr hp).1
  let k : Option (Point μ) → Cardinal.{u}
    | none => μ
    | some z => (Ordinal.ToType.mk.symm z).val.card
  let X := {x | Possible a (k x)}
  let b (x : X) := k x.val
  have hb (x) : Possible a (b x) := x.property
  have hk (ν) (hn : Possible a ν) : ν ∈ range b := by
    suffices ∃ x, k x = ν by
      obtain ⟨x,rfl⟩ := this
      exact ⟨⟨x,hn⟩,rfl⟩
    rcases hn.le_pointwise.eq_or_lt with rfl | hh
    · exact ⟨none,rfl⟩
    exact ⟨some (Ordinal.ToType.mk ⟨ν.ord,ord_lt_ord.mpr hh⟩),
      by simp only [k,OrderIso.symm_apply_apply,card_ord]⟩
  have hm' := hm.1.aleph0_le
  have hX : #X ≤ μ := by
    apply (mk_set_le _).trans
    rw [mk_option,mk_ord_toType,add_one_eq hm']
  have hl (x) : δ < b x := by
    obtain ⟨i,hle⟩ := (hb x).lower hr
    exact (ha i).trans_le hle
  letI : Nonempty X := ⟨⟨none,hm⟩⟩
  obtain ⟨p,d,h⟩ := cutReading_exists hr hp hb hk
  obtain ⟨V,hV,hv⟩ := h.ample hr hd hu hi ha (fun x => (hb x).1) hl
    hm' hX (fun x => (hb x).le_pointwise)
  exact ⟨V,le_antisymm hV (Order.cof_le (hv.cofinal hd)),hv⟩

end InfinitaryCombinatorics.PCF
