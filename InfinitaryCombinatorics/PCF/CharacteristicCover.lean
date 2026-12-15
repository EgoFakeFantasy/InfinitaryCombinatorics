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
theorem cutReading_with_maxima [Nonempty X] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hk : ∀ μ, Possible a μ → μ ∈ range b) :
    ∃ p d, CutReading a b p d ∧ ∀ S, S.Nonempty →
      OnSupport a S (b (p S)) ∧ (∀ ν, OnSupport a S ν → ν ≤ b (p S)) := by
  classical
  obtain ⟨B,hB⟩ := closed_generators_for hr hp b
  let J (x) := (belowIdeal a (b x)).localize (· ∈ (B x))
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
  refine ⟨p,d,⟨rank,?_⟩,hpeak⟩
  intro S hS v t ht T hT
  have hc : (belowIdeal a (Order.succ (b (p S)))).Small (· ∈ S) :=
    (below_iff_onSupport hr).mpr fun _ hw => Order.lt_succ_iff.mpr ((hpeak S hS).2 _ hw)
  have he : (J (p S)).Eventually fun i => v i < d (p S) t i :=
    (J (p S)).eventually_mono ((J (p S)).eventually_and (hRank v (p S)) ((s (p S)).increasing ht))
      fun i h => (show v i ≤ d (p S) (rank v (p S)) i from h.1).trans_lt (lt_of_le_not_ge h.2.1 h.2.2)
  have hsm : (belowIdeal a (b (p S))).Small (· ∈ T) := by
    apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small
      (((hB (p S)).1 S).mp hc) he)
    intro i hi
    exact or_iff_not_imp_left.mpr fun hn => ⟨not_lt.mpr hi.2,
      Classical.byContradiction fun hm => hn ⟨hi.1,hm⟩⟩
  exact (below_iff_onSupport hr).mp hsm _ (hpeak T hT).1

theorem cutReading_with_peaks [Nonempty X] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hk : ∀ μ, Possible a μ → μ ∈ range b) :
    ∃ p d, CutReading a b p d ∧ ∀ S, S.Nonempty → OnSupport a S (b (p S)) := by
  obtain ⟨p,d,h,hp'⟩ := cutReading_with_maxima hr hp hb hk
  exact ⟨p,d,h,fun S hs => (hp' S hs).1⟩

theorem cutReading_exists [Nonempty X] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hb : ∀ x, Possible a (b x))
    (hk : ∀ μ, Possible a μ → μ ∈ range b) :
    ∃ p d, CutReading a b p d := by
  obtain ⟨p,d,h,_⟩ := cutReading_with_peaks hr hp hb hk
  exact ⟨p,d,h⟩

/-- The activated supports are closed under actual comparisons of two
stages. Every stage of an activated row, including earlier ones, is
bounded by the final cut. Unactivated rows need not be bounded there. -/
theorem reading_history_adaptive (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (ha : ∀ i, δ < a i)
    (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (p : Set I → X) (d : ∀ x, Point (b x) → Section a) (rank : Section a → Section b)
    (seed : ∀ t : Point δ, (Iio t → Section a) → Set I)
    (F : ∀ t : Point δ, (Iio t → Section a) → Section a → Section a) :
    ∃ (r : Point δ → Section a) (w : Point δ → Section b) (c : Section a)
      (q : Section b) (A : Set (Set I)), (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      (∀ x, ContinuousCut (fun t => w t x) (q x)) ∧
      (∀ t u, t < u → ∀ i, F t (fun z => r z.val) (r t) i < r u i) ∧
      (∀ t u, t < u → ∀ x, rank (r t) x < w u x) ∧
      (∀ t, seed t (fun z => r z.val) ∈ A) ∧
      (∀ S ∈ A, ∀ t u, S ∩ {i | d (p S) (w u (p S)) i ≤ r t i} ∈ A) ∧
      ∀ S ∈ A, ∀ t i, d (p S) (w t (p S)) i < c i := by
  classical
  let g := Sum.elim a b
  let R (v : Section g) : Section a := fun i => v (.inl i)
  let W (v : Section g) : Section b := fun x => v (.inr x)
  let step (S : Set I) (v v' : Section g) :=
    S ∩ {i | d (p S) (W v' (p S)) i ≤ R v i}
  let active (t : Point δ) (z : Iio t → Section g) :=
    ⋃ s : Iio t, pairClosure (seed s.val fun j => R (z
      ⟨j.val,lt_trans (mem_Iio.mp j.property) (mem_Iio.mp s.property)⟩)) step z
  have hbound (t : Point δ) (z : Iio t → Section g) :
      ∃ y : Section a, ∀ S ∈ active t z, ∀ u : Iio t, ∀ i,
        d (p S) (W (z u) (p S)) i < y i := by
    let P := active t z
    have hP : #P < δ := mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hd
      (initial_small t) (fun _ => pairClosure_small hd hu _ _ (initial_small t)))
    have hn : #(P × Iio t) < δ := by
      simp only [mk_prod,lift_id]
      exact mul_lt_of_lt hu.le hP (initial_small t)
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
  let C (s) := seed s fun j => R (v j.val)
  let A := ⋃ s, pairClosure (C s) step v
  refine ⟨fun t => R (v t),fun t => W (v t),R e,W e,A,fun i => he (.inl i),
    fun x => he (.inr x),fun t u h i => (le_max_right _ _).trans_lt (hs t u h (.inl i)),
    fun t u h x => hs t u h (.inr x),fun t => mem_iUnion.mpr ⟨t,fun _ h0 _ => h0⟩,?_,?_⟩
  · intro S hS t u
    obtain ⟨j,hj⟩ := mem_iUnion.mp hS
    exact mem_iUnion.mpr ⟨j,pairClosure_step hj t u⟩
  intro S hS t i
  obtain ⟨j,hj⟩ := mem_iUnion.mp hS
  let P (t : Point δ) := pairClosure (C j) step (fun u : Iio t => v u.val)
  have mono {t u : Point δ} (h : t ≤ u) : P t ⊆ P u := by
    apply pairClosure_mono
    rintro _ ⟨m,rfl⟩
    exact ⟨⟨m.val,lt_of_lt_of_le m.property h⟩,rfl⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have sub : pairClosure (C j) step v ⊆ ⋃ t, P t := by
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
  obtain ⟨s,hs'⟩ := mem_iUnion.mp (sub hj)
  obtain ⟨u,hu'⟩ := exists_gt (max j (max s t))
  have hl := (le_max_right _ _).trans_lt hu'
  obtain ⟨w,hw⟩ := exists_gt u
  have htmp := hy u (fun z => v z.val) S
    (mem_iUnion.mpr ⟨⟨j,(le_max_left _ _).trans_lt hu'⟩,mono ((le_max_left _ _).trans hl.le) hs'⟩)
    ⟨t,(le_max_right _ _).trans_lt hl⟩ i
  exact htmp.trans ((le_max_left _ _).trans_lt
    ((hs u w hw (.inl i)).trans ((he (.inl i)).lt w)))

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
  obtain ⟨r,w,c,q,A,hc,hq,hF,hR,h₀,hA,hb'⟩ :=
    reading_history_adaptive hr hd hu ha hb hx p d rank (fun _ _ => univ) F
  obtain ⟨t⟩ := point_nonempty hd
  exact ⟨r,w,c,q,A,hc,hq,hF,hR,h₀ t,hA,hb'⟩

/-- The same sequence can be read on each support requested during its
construction. The code may depend on the stage. No global size bound
on the whole coordinate set is imposed. -/
def AdaptiveCuts (a : I → Cardinal.{u}) (δ : Cardinal.{u}) (V : Set (Section a)) : Prop :=
  ∀ (seed : ∀ t : Point δ, (Iio t → Section a) → Set I), (∀ t h, #(seed t h) < δ) →
    ∀ F : ∀ t : Point δ, (Iio t → Section a) → Section a → Section a,
    ∃ (r : Point δ → Section a) (c : Section a),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      (∀ t u, t < u → ∀ i, F t (fun z => r z.val) (r t) i < r u i) ∧
      ∀ t, ∃ v ∈ V, ∀ i ∈ seed t (fun z => r z.val), v i = c i

/-- Comparison rows need drop in rank only on nonempty small supports.
No row has to work on the entire index set. -/
structure SmallCutReading (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (p : Set I → X) (d : ∀ x, Point (b x) → Section a) (δ : Cardinal.{u}) : Prop where
  drops : ∃ rank : Section a → Section b, ∀ (S : Set I), S.Nonempty → #S < δ →
    ∀ (v : Section a) (t : Point (b (p S))), rank v (p S) < t →
        let T := S ∩ {i | d (p S) t i ≤ v i}
        T.Nonempty → b (p T) < b (p S)

/-- The comparison index may depend on the support, even for two
supports charged to the *same* row. -/
structure LocalCutReading (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (p : Set I → X) (d : ∀ x, Point (b x) → Section a) (δ : Cardinal.{u}) : Prop where
  drops : ∃ weight : Set I → Cardinal.{u}, ∀ S : Set I, S.Nonempty → #S < δ → ∀ v : Section a,
    ∃ k : Point (b (p S)), ∀ t : Point (b (p S)), k < t →
        let T := S ∩ {i | d (p S) t i ≤ v i}
        T.Nonempty → weight T < weight S

/-- A single codebook: intersect clubs only on the small support in
question and charge only the labels selected on small supports. -/
theorem LocalCutReading.adaptive (hc : LocalCutReading a b p d δ)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ha : ∀ i, δ < a i) (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (hm : ℵ₀ ≤ M) (Y : Set X) (hsize : #Y ≤ M) (hle : ∀ x ∈ Y, b x ≤ M)
    (hpeak : ∀ S : Set I, S.Nonempty → #S < δ → p S ∈ Y) :
    ∃ V : Set (Section a), #V ≤ M ∧ AdaptiveCuts a δ V := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨weight,hdrop⟩ := hc.drops
  have localRank (v : Section a) (S : Set I) : ∃ k : Point (b (p S)),
      S.Nonempty → #S < δ → ∀ t : Point (b (p S)), k < t →
        let T := S ∩ {i | d (p S) t i ≤ v i}
        T.Nonempty → weight T < weight S := by
    by_cases h : S.Nonempty ∧ #S < δ
    · obtain ⟨k,hk⟩ := hdrop S h.1 h.2 v
      exact ⟨k,fun _ _ => hk⟩
    obtain ⟨k⟩ := point_nonempty (hb (p S))
    exact ⟨k,fun hn hs => (h ⟨hn,hs⟩).elim⟩
  choose rank hRank using localRank
  choose z' hz' using fun (x : X) (i : I) =>
    tight_club_envelope (a := fun _ : PUnit.{u+1} => a i) (fun _ => hr i) hd hu
      (by simpa using (one_lt_aleph0.trans hu)) (fun _ => ha i) (fun t _ => d x t i)
  let e (x) (u : Point (b x)) : Section a := fun i => z' x i u PUnit.unit
  let U := ⋃ x : Y, range (e x.val)
  have hU : #U ≤ M := union_size hm hsize (fun x =>
    mk_range_le.trans ((mk_ord_toType _).trans_le (hle x x.property)))
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  let code (L : Finset U) : Section a := fun i =>
    if h : L.Nonempty then L.sup' h (fun v => v.val i) else z i
  have hf : #(Finset U) ≤ M := by
    apply (mk_le_of_surjective (f := List.toFinset) (fun s => ⟨s.toList,s.toList_toFinset⟩)).trans
    exact (mk_list_le_max _).trans (max_le hm hU)
  refine ⟨range code,mk_range_le.trans hf,fun seed hseed F => ?_⟩
  obtain ⟨r,w,c,q,A,hcut,hq,hF,hR,h0,hstep,hbound⟩ :=
    reading_history_adaptive (b := b ∘ p) hr hd hu ha (fun S => hb (p S))
      (fun S => hx (p S)) id (fun S => d (p S)) rank seed F
  let read (S : Set I) : Prop :=
    ∃ L : Finset U, (∀ y ∈ L, ∀ i, y.val i ≤ c i) ∧
      ∀ i ∈ S, ∃ y ∈ L, y.val i = c i
  have rempty (S : Set I) (hn : ¬ S.Nonempty) : read S :=
    ⟨∅,by simp,fun i h => (hn ⟨i,h⟩).elim⟩
  have readAll (ν : Cardinal.{u}) : ∀ S ∈ A, #S < δ → weight S = ν → read S := by
    induction ν using Cardinal.lt_wf.induction with
    | ind ν ih =>
      rintro S hS hsmall rfl
      by_cases hn : S.Nonempty
      · let x := p S
        let g : U := ⟨e x (q S),mem_iUnion.mpr ⟨⟨x,hpeak S hn hsmall⟩,mem_range_self _⟩⟩
        have hpath (i : I) := hz' x i _ _ (hq S)
        choose D hD hlo using fun i : S => (hpath i.val).1
        have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
        have hclub := IsClub.iInter (hco.trans_ne hu.ne')
          (by simpa only [lift_id,hco] using hsmall) hD
        obtain ⟨t,ht⟩ := ContinuousCut.catch_below (a := fun i : S => a i.val)
          (r := fun t i => r t i.val) (c := fun i => c i.val) hd hsmall
          (fun i => hcut _) (fun i => g.val i.val)
        obtain ⟨s,hs⟩ := exists_gt t
        obtain ⟨u,hu',hsu⟩ := hclub.isCofinal s
        have htu := hs.trans_le hsu
        let T := S ∩ {i | d x (w u S) i ≤ r t i}
        have hT : read T := by
          by_cases hm : T.Nonempty
          · exact ih _ (hRank _ S hn hsmall _ (hR _ _ htu S) hm) T (hstep S hS t u)
              ((mk_le_mk_of_subset inter_subset_left).trans_lt hsmall) rfl
          exact rempty T hm
        obtain ⟨L,hL,heq⟩ := hT
        have hg (i) : g.val i ≤ c i :=
          (hpath i).2 (fun _ => c i) (fun t _ => hbound S hS t i) PUnit.unit
        refine ⟨insert g L,?_,?_⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | h
          · exact hg
          exact hL _ h
        intro i hi'
        by_cases hm : d x (w u S) i ≤ r t i
        · obtain ⟨y,hy,hy'⟩ := heq i ⟨hi',hm⟩
          exact ⟨y,Finset.mem_insert_of_mem hy,hy'⟩
        have hlt := hlo ⟨i,hi'⟩ u (mem_iInter.mp hu' _) PUnit.unit
        exact ⟨g,Finset.mem_insert_self _ _,le_antisymm (hg i) (le_of_not_gt fun lt =>
          hm (hlt.trans (ht t le_rfl ⟨i,hi'⟩ lt)).le)⟩
      exact rempty S hn
  refine ⟨r,c,hcut,hF,fun t => ?_⟩
  obtain ⟨L,hL,heq⟩ := readAll _ _ (h0 t) (hseed _ _) rfl
  refine ⟨code L,mem_range_self L,fun i hi => ?_⟩
  obtain ⟨v,hv,hvi⟩ := heq i hi
  have hn : L.Nonempty := ⟨v,hv⟩
  simp only [code,dif_pos hn]
  exact le_antisymm (Finset.sup'_le _ _ fun v hv => hL _ hv i)
    (hvi.symm.trans_le (Finset.le_sup' (fun v => v.val i) hv))

/-- A single codebook: intersect clubs only on the small support in
question and charge only the labels selected on small supports. -/
theorem SmallCutReading.adaptive (hc : SmallCutReading a b p d δ)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ha : ∀ i, δ < a i) (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (hm : ℵ₀ ≤ M) (Y : Set X) (hsize : #Y ≤ M) (hle : ∀ x ∈ Y, b x ≤ M)
    (hpeak : ∀ S : Set I, S.Nonempty → #S < δ → p S ∈ Y) :
    ∃ V : Set (Section a), #V ≤ M ∧ AdaptiveCuts a δ V := by
  obtain ⟨r,hr'⟩ := hc.drops
  have h : LocalCutReading a b p d δ :=
    ⟨fun S => b (p S),fun S hn hs v => ⟨r v (p S),hr' S hn hs v⟩⟩
  exact h.adaptive hr hd hu ha hb hx hm Y hsize hle hpeak

/-- A single codebook: intersect clubs only on the small support in
question and charge only the labels selected on small supports. -/
theorem CutReading.adaptive (hc : CutReading a b p d)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ha : ∀ i, δ < a i) (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (hm : ℵ₀ ≤ M) (Y : Set X) (hsize : #Y ≤ M) (hle : ∀ x ∈ Y, b x ≤ M)
    (hpeak : ∀ S : Set I, S.Nonempty → #S < δ → p S ∈ Y) :
    ∃ V : Set (Section a), #V ≤ M ∧ AdaptiveCuts a δ V := by
  obtain ⟨r,hr'⟩ := hc.drops
  have h : SmallCutReading a b p d δ := ⟨r,fun S hS _ => hr' S hS⟩
  exact h.adaptive hr hd hu ha hb hx hm Y hsize hle hpeak

/-- A uniform finite codebook for cuts satisfying arbitrary prescribed
history requirements. `M` only bounds the number and lengths of the
rows, not the number of all subsets of the index set. -/
theorem CutReading.ample [Nonempty I] (hc : CutReading a b p d)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hi : #I < δ) (ha : ∀ i, δ < a i)
    (hb : ∀ x, (b x).IsRegular) (hx : ∀ x, δ < b x)
    (hm : ℵ₀ ≤ M) (hsize : #X ≤ M) (hle : ∀ x, b x ≤ M) :
    ∃ V : Set (Section a), #V ≤ M ∧ AmpleCuts a δ V := by
  have hU : #(univ : Set X) ≤ M := by simpa using hsize
  obtain ⟨V,hV,h⟩ := hc.adaptive hr hd hu ha hb hx hm univ hU (fun x _ => hle x)
    (fun _ _ _ => mem_univ _)
  have hi' : #(univ : Set I) < δ := by simpa using hi
  refine ⟨V,hV,fun F => ?_⟩
  obtain ⟨r,c,hr',hF,hc'⟩ := h (fun _ _ => univ) (fun _ _ => hi') F
  obtain ⟨t⟩ := point_nonempty hd
  obtain ⟨v,hv,hvc⟩ := hc' t
  have he : v = c := funext fun i => hvc i (mem_univ _)
  exact ⟨r,c,he ▸ hv,hr',hF⟩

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

/-- The local spectral bound suffices for a single adaptive codebook,
even if the full product has larger cofinality. -/
theorem adaptive_characteristic_cover [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ha : ∀ i, δ < a i) (hm : ℵ₀ ≤ M)
    (hlocal : ∀ (S : Set I), #S < δ → ∀ ν, OnSupport a S ν → ν ≤ M) :
    ∃ V : Set (Section a), #V ≤ M ∧ AdaptiveCuts a δ V := by
  classical
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  let X := Quotient (Setoid.ker k)
  let b : X → Cardinal.{u} := Quotient.lift k fun _ _ h => h
  have hb (x) : Possible a (b x) := by
    obtain ⟨s,rfl⟩ := Quotient.mk_surjective x
    exact (hk _).mpr (mem_range_self s)
  have hbk (ν) (hv : Possible a ν) : ν ∈ range b := by
    obtain ⟨s,rfl⟩ := (hk _).mp hv
    exact ⟨Quotient.mk _ s,rfl⟩
  have hin : Function.Injective b := by
    intro x y h
    obtain ⟨s,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨t,rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound h
  have hx (x) : δ < b x := by
    obtain ⟨i,hle⟩ := (hb x).lower hr
    exact (ha i).trans_le hle
  let Y := {x : X | b x ≤ M}
  let val : Option (Point M) → Cardinal.{u}
    | none => M
    | some z => (Ordinal.ToType.mk.symm z).val.card
  have code (y : Y) : ∃ t, val t = b y.val := by
    rcases (show b y.val ≤ M from y.property).eq_or_lt with he | hlt
    · exact ⟨none,he.symm⟩
    exact ⟨some (Ordinal.ToType.mk ⟨(b y.val).ord,ord_lt_ord.mpr hlt⟩),
      by simp only [val,OrderIso.symm_apply_apply,card_ord]⟩
  choose f hf using code
  have hfi : Function.Injective f := by
    intro y z he
    exact Subtype.ext (hin ((hf y).symm.trans ((congrArg val he).trans (hf z))))
  have hY : #Y ≤ M := by
    apply (mk_le_of_injective hfi).trans
    rw [mk_option,mk_ord_toType,add_one_eq hm]
  letI : Nonempty X := ⟨Quotient.mk _ ∅⟩
  obtain ⟨p,d,h,hpeak⟩ := cutReading_with_peaks hr hp hb hbk
  exact h.adaptive hr hd hu ha (fun x => (hb x).1) hx hm Y hY (fun _ h => h)
    (fun S hS hs => hlocal S hs _ (hpeak S hS))

/-- The codebook size is characterized by the small-support spectrum. -/
theorem adaptive_cuts_iff [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ha : ∀ i, δ < a i) (hm : ℵ₀ ≤ M) :
    (∃ V : Set (Section a), #V ≤ M ∧ AdaptiveCuts a δ V) ↔
      ∀ (S : Set I), #S < δ → ∀ ν, OnSupport a S ν → ν ≤ M := by
  classical
  refine ⟨?_,adaptive_characteristic_cover hr hp hd hu ha hm⟩
  rintro ⟨V,hV,h⟩ S hS ν hν
  have hw := (possible_restrict_iff hr S).mpr hν
  let f (v : V) : Section (fun i : S => a i.val) := fun i => v.val i.val
  refine hw.le_pointwise.trans ((Order.cof_le (s := range f) ?_).trans (mk_range_le.trans hV))
  intro g
  let d : Section a := fun i => if hi : i ∈ S then g ⟨i,hi⟩
    else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  obtain ⟨r,c,hc,hF,hv⟩ := h (fun _ _ => S) (fun _ _ => hS) (fun _ _ _ => d)
  obtain ⟨t⟩ := point_nonempty hd
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨u,htu⟩ := exists_gt t
  obtain ⟨v,hv,hvc⟩ := hv t
  refine ⟨f ⟨v,hv⟩,mem_range_self _,fun i => ?_⟩
  change g i ≤ v i.val
  rw [hvc _ i.property]
  simpa only [d,dif_pos i.property] using ((hF _ _ htu i.val).trans ((hc i.val).lt u)).le

end InfinitaryCombinatorics.PCF
