import Formalizations.UniversalNull.ForestExtract

/-! Successor step for extraction. Only the random coordinates are
reassociated. The category quantifier stays outermost throughout. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter KeyFiltration DiagonalDensity

open MeasureTheory Synchronous

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Z : Type*} [TopologicalSpace Z]
  [CompactSpace Z] [Nonempty Z] {μ : Measure (ι → Input)} {ν : Measure Input}
  [IsProbabilityMeasure ν] {c : ι → Cell} {r : κ → Cell} {D : Cell}
  {E : Set ((World Z × (ι → Input)) × Input)}

def LocalAction (μ : Measure (ι → Input)) (ν : Measure Input) (c : ι → Cell)
    (P : Set Input) (D : Cell) (E : Set ((World Z × (ι → Input)) × Input)) : Prop :=
  ∀ g : Move, (∀ z ∈ P, g • z = z) → ∀ᶠ w in orderFilter Z μ,
    w.2 ∈ rectangle c → (fun i => g • w.2 i) ∈ rectangle c →
      ∀ᵐ z ∂ν, z ∈ cyl D → g • z ∈ cyl D →
        (((g • w.1,fun i => g • w.2 i),g • z) ∈ E ↔ (w,z) ∈ E)

def massAt (ν : Measure Input) (E : Set ((World Z × (ι → Input)) × Input))
    (d : Cell) (w : World Z × (ι → Input)) :=
  Synchronous.average ν (Prod.mk w ⁻¹' E) (cyl d)

omit [Fintype ι] [Fintype κ] [CompactSpace Z] [Nonempty Z] [IsProbabilityMeasure ν] in
theorem LocalAction.test (inv : LocalAction μ ν c (support r) D E)
    {d : Cell} (sub : cyl d ⊆ cyl D) (B : ℝ → Prop) :
    Stable μ c (support (addCell r d)) {w | B (massAt ν E d w)} := by
  intro g fix
  rw [support_add] at fix
  filter_upwards [inv g (fun _ e => fix _ (Or.inl e))] with w hw
  intro a b
  have e : massAt ν E d (g • w.1,fun i => g • w.2 i) = massAt ν E d w := by
    unfold massAt Synchronous.average Measure.real
    congr 2
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [hw a b] with z hz
    by_cases h : z ∈ cyl d
    · rw [fix z (Or.inr h)] at hz
      exact and_congr Iff.rfl (hz (sub h) (sub h))
    exact iff_of_false (fun t => h t.1) (fun t => h t.1)
  exact iff_of_eq (congrArg B e)

theorem lower_on_piece
    (hc : Apart c) (dis : Disjoint (support r) (cyl D))
    (space : Disjoint (support r ∪ cyl D) (support c))
    (pos : μ (rectangle c) ≠ 0) (pc : ∀ d, 0 < ν.real (cyl d))
    (ih : ∀ d, cyl d ⊆ cyl D → Extract Z μ c (support (addCell r d)))
    (me : MeasurableSet E) (inv : LocalAction μ ν c (support r) D E)
    {a : ℝ} (large : ∃ᶠ w in orderFilter Z μ,
      w.2 ∈ rectangle c ∧ a < massAt ν E D w) :
    ∃ W, Basic c (support r) W ∧ ∃ d t, cyl d ⊆ cyl D ∧ (t : Label Z).val.Nonempty ∧
      ∀ᶠ w in orderFilter Z μ, w ∈ W → w.1 ∈ mark t d → a ≤ massAt ν E d w := by
  classical
  have hm (d) : Measurable (massAt ν E d) := mass_measurable me (cyl_measurable d)
  obtain ⟨V,hv,up⟩ := ih D Subset.rfl {w | a < massAt ν E D w}
    (measurableSet_lt measurable_const (hm D)) (inv.test Subset.rfl (a < ·)) large
  obtain ⟨W,hw,p,⟨x,hx⟩,rfl⟩ := split_basic hv
  obtain ⟨n,d,t,cov,apart,rows⟩ := partition p D
  have sub (i) : cyl (d i) ⊆ cyl D := by
    rw [← cov]; exact subset_iUnion (fun j => cyl (d j)) i
  have ne (i) : (t i).val.Nonempty := by
    have h := put_mem (d i) (fun _ => false)
    rw [← rows i _ h]
    exact ⟨_,hx _ (sub i h)⟩
  let bad (i) := {w : World Z × (ι → Input) | w.1 ∈ mark (t i) (d i) ∧ massAt ν E (d i) w < a}
  by_contra no
  have step (i) (U) (hu : Basic c (support r) U) (inc : U ⊆ W) :
      ∃ A, Basic c (support r) A ∧ A ⊆ U ∧ ∃ q : Box Z,
        (guardOn (cyl (d i)) q).Nonempty ∧
        ∀ᶠ w in orderFilter Z μ, w ∈ attach A (d i) q → w ∈ bad i := by
    apply (ih (d i) (sub i)).refine hc
      (space.mono_left (union_subset_union_right _ (sub i))) pos hu
    · exact (((mark_open _ _).measurableSet.preimage measurable_fst).inter
        (measurableSet_lt (hm _) measurable_const))
    · intro g fix
      filter_upwards [inv.test (sub i) (· < a) g fix] with w he
      intro h k
      have eq : g • w.1 ∈ mark (t i) (d i) ↔ w.1 ∈ mark (t i) (d i) := by
        rw [support_add] at fix
        have e (y) (hy : y ∈ cyl (d i)) : (g • w.1).val y = w.1.val y :=
          congrArg w.1.val (inv_smul_eq_iff.mpr (fix y (Or.inr hy)).symm)
        constructor
        · intro h y hy; rw [← e y hy]; exact h y hy
        intro h y hy; rw [e y hy]; exact h y hy
      exact and_congr eq (he h k)
    intro off
    apply no
    exact ⟨U,hu,d i,t i,sub i,ne i,off.mono fun _ h a' b' =>
      le_of_not_gt fun low => h ⟨a',b',low⟩⟩
  obtain ⟨w,⟨hw',lo⟩,high⟩ :=
    ((simultaneous_refinement apart cov hc dis space pos hw bad step).and_eventually up).exists
  have h : a < massAt ν E D w := high ⟨hw',by
    intro y hy
    rw [← cov] at hy
    obtain ⟨i,e⟩ := mem_iUnion.mp hy
    rw [rows i y e]
    exact (lo i).1 y e⟩
  apply h.not_ge
  unfold massAt
  rw [← cov]
  exact partition_bound (fun i => cyl_measurable (d i)) (fun i => pc (d i)) apart
    (fun i => (lo i).2) (by rw [cov]; exact pc D)

omit [CompactSpace Z] [Nonempty Z] in
theorem relative_transport (dis : Disjoint (support r) (cyl D))
    (old : Disjoint (cyl D) (support c))
    {d e : Cell} (hd : cyl d ⊆ cyl D) (he : cyl e ⊆ cyl D) :
    ∃ g : Move, (∀ z ∈ cyl e, g • z = put d (tail e z)) ∧
      (∀ z ∈ cyl d, g⁻¹ • z ∈ cyl e) ∧ ∀ z ∈ support r ∪ support c, g • z = z := by
  let m := Finset.univ.sup (fun i => (r i).2.1) + Finset.univ.sup (fun i => (c i).2.1) +
    e.2.1 + d.2.1 + 1
  let k := root m
  have ek : Disjoint (cyl e) (cyl k) := diff_key (show e.2.1 ≠ m by unfold m; omega)
  have kd : Disjoint (cyl k) (cyl d) := diff_key (show m ≠ d.2.1 by unfold m; omega)
  let g := swap _ _ kd * swap _ _ ek
  have f (z) (h : z ∈ cyl e) : g • z = put d (tail e z) := by
    unfold g
    rw [mul_smul,swap_apply ek,exchange_left h,swap_apply kd,exchange_left (put_mem _ _),tail_put]
  refine ⟨g,f,?_,?_⟩
  · intro z h
    have a := f _ (put_mem e (tail d z))
    rw [tail_put,put_tail h] at a
    rw [← a,inv_smul_smul]
    exact put_mem _ _
  intro z h
  have out : z ∉ cyl D := fun a => h.elim (fun b => disjoint_left.mp dis b a)
    (fun b => disjoint_left.mp old a b)
  have nk : z ∉ cyl k := by
    intro hk
    have eq : z.1 = m := key_of_mem hk
    unfold m at eq
    rcases h with h|h
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have := Finset.le_sup (f := fun j => (r j).2.1) (Finset.mem_univ i)
      rw [key_of_mem hi] at eq
      omega
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have := Finset.le_sup (f := fun j => (c j).2.1) (Finset.mem_univ i)
    rw [key_of_mem hi] at eq
    omega
  unfold g
  rw [mul_smul,swap_apply ek,exchange_out (fun a => out (he a)) nk,swap_apply kd,
    exchange_out nk (fun a => out (hd a))]

variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]

omit [CompactSpace Z] [Nonempty Z] in
theorem spread_piece (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (dis : Disjoint (support r) (cyl D)) (old : Disjoint (cyl D) (support c))
    (me : MeasurableSet E) (inv : LocalAction μ (law b a) c (support r) D E)
    {W : Set (World Z × (ι → Input))} (hw : Basic c (support r) W)
    {d : Cell} {t : Label Z} {s : ℝ} (hd : cyl d ⊆ cyl D)
    (lo : ∀ᶠ w in orderFilter Z μ, w ∈ W → w.1 ∈ mark t d → s ≤ massAt (law b a) E d w) :
    ∀ᶠ w in orderFilter Z μ, w ∈ W → ∀ e, cyl e ⊆ cyl D →
      w.1 ∈ mark t e → s ≤ massAt (law b a) E e w := by
  suffices ∀ e, ∀ᶠ w in orderFilter Z μ, w ∈ W → cyl e ⊆ cyl D →
      w.1 ∈ mark t e → s ≤ massAt (law b a) E e w from
    (eventually_countable_forall.mpr this).mono fun _ h a e => h e a
  intro e
  by_cases he : cyl e ⊆ cyl D
  · obtain ⟨g,f,back,fix⟩ := relative_transport dis old hd he
    have fr (z) (h : z ∈ support r) := fix z (Or.inl h)
    have tr := tendsto_residual_of_isOpenMap (continuous_move (Z := Z) g) (open_move g)
    apply eventually_curry_iff.mpr
    filter_upwards [tr.eventually (eventually_curry_iff.mp lo),
      eventually_curry_iff.mp (inv g fr)] with x hx hi
    filter_upwards [hx,hi] with y hy h
    intro w _ ht
    have yc : y ∈ rectangle c := by
      obtain ⟨p,u,rfl,_,_⟩ := hw
      exact w.2.1
    have ye : (fun i => g • y i) = y := funext fun i =>
      fix _ (Or.inr (mem_iUnion.mpr ⟨i,yc i (mem_univ _)⟩))
    have gy : (fun i => g • y i) ∈ rectangle c := by rw [ye]; exact yc
    have h' := h yc gy
    have w' := (hw.invariant g fr x yc gy).mpr w
    change (g • x,fun i => g • y i) ∈ W at w'
    rw [ye] at w'
    have ge := hy w' (fun z hz => ht _ (back z hz))
    let K := Prod.mk (g • x,y) ⁻¹' E
    have eq := carry_average b a hb ha (measurable_move g) f K (measurable_prodMk_left me)
    change s ≤ Synchronous.average (law b a) K (cyl d) at ge
    rw [← eq] at ge
    apply ge.trans_eq
    unfold massAt Synchronous.average Measure.real
    congr 2
    apply measure_congr
    apply Filter.eventuallyEqSet_iff.mpr
    filter_upwards [h'] with z hz
    by_cases hze : z ∈ cyl e
    · have gz : g • z ∈ cyl D := hd (by rw [f z hze]; exact put_mem _ _)
      have rel : ((g • x,fun i => g • y i),g • z) ∈ E ↔ ((x,y),z) ∈ E := hz (he hze) gz
      rw [ye] at rel
      exact and_congr Iff.rfl rel
    exact iff_of_false (fun t => hze t.1) (fun t => hze t.1)
  exact Eventually.of_forall fun _ _ h => (he h).elim

omit [Fintype ι] [Nonempty Z] [CompactSpace Z] in
theorem local_threshold (pc : 0 < ν.real (cyl D))
    (hit : ∃ᶠ w in orderFilter Z μ, w.2 ∈ rectangle c ∧
      ∃ᵐ z ∂ν, z ∈ cyl D ∧ (w,z) ∈ E) :
    ∃ s : ℝ, 0 < s ∧ ∃ᶠ w in orderFilter Z μ,
      w.2 ∈ rectangle c ∧ s < massAt ν E D w := by
  by_contra no
  have tiny (q : ℚ) : ∀ᶠ w in orderFilter Z μ,
      w.2 ∈ rectangle c → 0 < (q : ℝ) → massAt ν E D w ≤ q := by
    by_cases h : 0 < (q : ℝ)
    · have neg : ¬ ∃ᶠ w in orderFilter Z μ,
          w.2 ∈ rectangle c ∧ (q : ℝ) < massAt ν E D w := fun p => no ⟨q,h,p⟩
      exact (not_frequently.mp neg).mono fun _ e a _ => le_of_not_gt fun l => e ⟨a,l⟩
    exact Eventually.of_forall fun _ _ a => (h a).elim
  obtain ⟨w,⟨hw,h⟩,lim⟩ := (hit.and_eventually (eventually_countable_forall.mpr tiny)).exists
  have pos : ν (cyl D ∩ Prod.mk w ⁻¹' E) ≠ 0 := frequently_ae_iff.mp h
  have gt : 0 < massAt ν E D w :=
    div_pos (ENNReal.toReal_pos pos (measure_ne_top _ _)) pc
  obtain ⟨q,hq,kq⟩ := exists_rat_btwn gt
  exact kq.not_ge (lim q hw hq)

theorem add_input (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})
    (hc : Apart c) (dis : Disjoint (support r) (cyl D))
    (space : Disjoint (support r ∪ cyl D) (support c))
    (pos : μ (rectangle c) ≠ 0)
    (ih : ∀ d, cyl d ⊆ cyl D → Extract Z μ c (support (addCell r d)))
    (me : MeasurableSet E) (inv : LocalAction μ (law b a) c (support r) D E)
    (hit : ∃ᶠ w in orderFilter Z μ, w.2 ∈ rectangle c ∧
      ∃ᵐ z ∂law b a, z ∈ cyl D ∧ (w,z) ∈ E) :
    ∃ W, Basic c (support r) W ∧ ∃ t : Label Z, t.val.Nonempty ∧
      ∀ᶠ w in orderFilter Z μ, ∀ᵐ z ∂law b a, w ∈ W → z ∈ cyl D →
        (∃ e, z ∈ cyl e ∧ w.1 ∈ mark t e) → (w,z) ∈ E := by
  have pc := mass_pos b a hb ha
  obtain ⟨s,hs,large⟩ := local_threshold (pc D) hit
  obtain ⟨W,hw,d,t,hd,ht,lo⟩ := lower_on_piece hc dis space pos pc ih me inv large
  refine ⟨W,hw,t,ht,?_⟩
  filter_upwards [spread_piece hb ha dis (space.mono_left subset_union_right) me inv hw hd lo] with w hw'
  have density := simultaneous (law b a) levels (law b a) (fun _ : Unit => id)
    (fun _ => QuasiMeasurePreserving.id _) generates (Prod.mk w ⁻¹' E)
    (me.preimage measurable_prodMk_left) (fun n z => cyl (slot n z)) slot_measurable
    (fun n z => pc (slot n z)) slot_atom (fun _ => 1) (half_pos hs)
  filter_upwards [density] with z hz
  rintro h j ⟨e,he,k⟩
  have freq : ∃ᶠ n in atTop, s / 2 < massAt (law b a) E (slot n z) w :=
    (((slot_basis e z he).and (slot_basis D z j)).mono fun n l =>
      (half_lt_self hs).trans_le (hw' h _ l.2 (mark_refine t e _ l.1 k))).frequently
  obtain ⟨_,got⟩ := hz (by simpa [massAt] using freq)
  exact got

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
