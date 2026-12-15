import InfinitaryCombinatorics.PCF.CharacteristicCover

/-!
# Recovering small sets from characteristic cuts

The set-sized combinatorics behind Abraham–Magidor, *Cardinal Arithmetic*,
Theorems 5.2 and 5.11. One binary operation records a point below an
earlier initial segment, the other recovers it. Normal paths to a common
cut share cofinally many entries, supplying the shared upper arguments.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X I : Type u} {a : I → Cardinal.{u}} {κ δ μ : Cardinal.{u}}

/-- Closure under one binary operation on the underlying set. -/
def pairHull (f : X → X → X) (S : Set X) : Set X :=
  {x | ∀ U : Set X, S ⊆ U → (∀ y ∈ U, ∀ z ∈ U, f y z ∈ U) → x ∈ U}

theorem subset_pairHull (f : X → X → X) (S : Set X) : S ⊆ pairHull f S :=
  fun _ h _ hs _ => hs h

theorem pairHull_closed {f : X → X → X} {S : Set X} {y z : X}
    (hy : y ∈ pairHull f S) (hz : z ∈ pairHull f S) : f y z ∈ pairHull f S :=
  fun U hs h => h _ (hy U hs h) _ (hz U hs h)

theorem pairHull_mono {f : X → X → X} {S T : Set X} (h : S ⊆ T) :
    pairHull f S ⊆ pairHull f T :=
  fun _ hm U ht hc => hm U (h.trans ht) hc

theorem pairHull_size {S : Set X} (hk : ℵ₀ ≤ κ) (hs : #S ≤ κ) (f : X → X → X) :
    #(pairHull f S) ≤ κ := by
  let step (s : Set X) := s ∪ range (fun p : s × s => f p.1.val p.2.val)
  let F : ℕ → Set X := Nat.rec S (fun _ s => step s)
  have hm : Monotone F := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have h : ∀ n, #↥(F n) ≤ κ := by
    intro n
    induction n with
    | zero => exact hs
    | succ n ih =>
      have hprod : #(↥(F n) × ↥(F n)) ≤ κ := by
        simp only [mk_prod,lift_id]
        exact (mul_le_mul' ih ih).trans_eq (mul_eq_self hk)
      exact (mk_union_le _ _).trans ((add_le_add ih (mk_range_le.trans hprod)).trans_eq
        (add_eq_self hk))
  have hsize : #(⋃ n, F n) ≤ κ := by
    rw [← sUnion_range]
    apply sUnion_size hk ((le_aleph0_iff_set_countable.mpr (countable_range F)).trans hk)
    rintro _ ⟨n,rfl⟩
    exact h n
  apply (mk_le_mk_of_subset ?_).trans hsize
  intro x hx
  apply hx
  · exact subset_iUnion F 0
  intro y hy z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨max i j + 1,?_⟩
  exact Or.inr ⟨(⟨y,hm (le_max_left _ _) hi⟩,⟨z,hm (le_max_right _ _) hj⟩),rfl⟩

/-- The embedded initial ordinal consists exactly of points whose
predecessor set is smaller than the source cardinal. -/
theorem initial_chart (h : κ ≤ μ) :
    ∃ e : Point κ ↪o Point μ, ∀ x, x ∈ range e ↔ #(Iio x) < κ := by
  have ht : Ordinal.type ((· < ·) : Point κ → Point κ → Prop) ≤
      Ordinal.type ((· < ·) : Point μ → Point μ → Prop) := by
    rw [Ordinal.type_toType,Ordinal.type_toType]
    exact ord_le_ord.mpr h
  obtain ⟨e⟩ := Ordinal.type_le_iff.mp ht
  refine ⟨e.toOrderEmbedding,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,rfl⟩
    have hsub : Iio (e y) ⊆ e '' Iio y := by
      intro v hv
      obtain ⟨z,rfl⟩ := e.mem_range_of_rel hv
      exact ⟨z,e.lt_iff_lt.mp hv,rfl⟩
    exact (mk_le_mk_of_subset hsub).trans_lt (mk_image_le.trans_lt (initial_small y))
  intro hx
  by_contra hn
  have hu (y) : e y < x := lt_of_not_ge (fun h => hn (e.mem_range_of_le h))
  let g (y : Point κ) : Iio x := ⟨e y,hu y⟩
  have hi : Function.Injective g := fun _ _ he =>
    e.toOrderEmbedding.injective (congrArg Subtype.val he)
  exact hx.not_ge ((mk_ord_toType _).symm.trans_le (mk_le_of_injective hi))

/-- A point x below y can be coded by z of strictly smaller
predecessor cardinality than that of y, decoded from y and z. -/
theorem descending_codes (μ : Cardinal.{u}) :
    ∃ f g : Point μ → Point μ → Point μ,
      ∀ y x, x < y → #(Iio (f y x)) < #(Iio y) ∧ g y (f y x) = x := by
  classical
  choose e he using fun y : Point μ => initial_chart (initial_small y).le
  have hh (y : Point μ) : Nonempty (Iio y ≃ Point #(Iio y)) :=
    Cardinal.eq.mp (mk_ord_toType _).symm
  let d y := Classical.choice (hh y)
  let u (y) (x : Iio y) := e y (d y x)
  have hinj (y) : Function.Injective (u y) := (e y).injective.comp (d y).injective
  let f (y x : Point μ) := if h : x < y then u y ⟨x,h⟩ else y
  let g (y : Point μ) := Function.extend (u y) Subtype.val (fun _ => y)
  refine ⟨f,g,fun y x h => ?_⟩
  simp only [f,dif_pos h,g,(hinj y).extend_apply,and_true]
  exact (he y _).mp (mem_range_self (d y ⟨x,h⟩))

/-- Normal paths to the same cut supply common points above any lower
bound. The uncountable cofinality hypothesis ensures club intersection. -/
theorem ContinuousCut.common (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {v w : Point δ → Point κ} {q : Point κ}
    (hv : ContinuousCut v q) (hw : ContinuousCut w q) {z} (hz : z < q) :
    ∃ t u, z < v t ∧ v t = w u := by
  have he := isClub_range_of_isNormal_of_isCofinal hw.into.1 hw.into.2
  have hc := isClub_preimage_of_isNormal_of_isCofinal hv.into.1 hv.into.2
    ((hv.cof hd).trans_ne hu.ne') he
  obtain ⟨s,hs⟩ := hv.cofinal z hz
  obtain ⟨t,⟨u,h⟩,ht⟩ := hc.isCofinal s
  exact ⟨t,u,hs.trans_le (hv.normal.strictMono.monotone ht),(congrArg Subtype.val h).symm⟩

/-- For a prescribed target S, find a closed hull of S whose
characteristic function is an actual member of V. -/
theorem AmpleCuts.capture {V : Set (Section a)} (hv : AmpleCuts a δ V)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I ≤ δ) (ha : ∀ i, δ < a i) (e : ∀ i, Point (a i) ↪ X)
    (f : X → X → X) (S : Set X) (hs : #S ≤ δ) :
    ∃ (c : Section a) (r : Point δ → Section a) (M : Set X),
      c ∈ V ∧ (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧ S ⊆ M ∧
      (∀ y ∈ M, ∀ z ∈ M, f y z ∈ M) ∧ (∀ t i, e i (r t i) ∈ M) ∧
      ∀ i x, e i x ∈ M → x < c i := by
  classical
  let H (t : Point δ) (v : Iio t → Section a) :=
    pairHull f (S ∪ ⋃ i, range fun s => e i (v s i))
  have hH (t : Point δ) (v : Iio t → Section a) : #↥(H t v) ≤ δ := by
    apply pairHull_size hd.aleph0_le
    exact (mk_union_le _ _).trans ((add_le_add hs (union_size hd.aleph0_le hi
      (fun _ => mk_range_le.trans (initial_small t).le))).trans_eq (add_eq_self hd.aleph0_le))
  have bound (t : Point δ) (v : Iio t → Section a) (i : I) :
      ∃ y : Point (a i), ∀ x, e i x ∈ H t v → x < y := by
    obtain ⟨y,hy⟩ := strict_bound (hr i)
      ((mk_preimage_of_injective (e i) (H t v) (e i).injective).trans_lt
        ((hH t v).trans_lt (ha i))) Subtype.val
    exact ⟨y,fun x hx => hy ⟨x,hx⟩⟩
  choose F hF using bound
  obtain ⟨r,c,hc,hr',h⟩ := hv (fun t v _ => F t v)
  let B (t : Point δ) := H t (fun s => r s.val)
  have hm : Monotone B := by
    intro t u htu
    apply pairHull_mono
    apply union_subset_union_right
    refine iUnion_mono (fun i => ?_)
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨s.val,lt_of_lt_of_le s.property htu⟩,rfl⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  obtain ⟨w⟩ := point_nonempty hd
  refine ⟨c,r,⋃ t, B t,hc,hr',fun _ hx => mem_iUnion.mpr
    ⟨w,subset_pairHull _ _ (.inl hx)⟩,?_,?_,?_⟩
  · intro y hy z hz
    obtain ⟨s,hs'⟩ := mem_iUnion.mp hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨max s t,pairHull_closed (hm (le_max_left _ _) hs')
      (hm (le_max_right _ _) ht)⟩
  · intro t i
    obtain ⟨u,hlt⟩ := exists_gt t
    exact mem_iUnion.mpr ⟨u,subset_pairHull _ _
      (.inr (mem_iUnion.mpr ⟨i,⟨⟨t,hlt⟩,rfl⟩⟩))⟩
  intro i x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  obtain ⟨u,hlt⟩ := exists_gt t
  exact (hF t _ i x ht).trans ((h t u hlt i).trans ((hr' i).lt u))

/-- The initial-cardinality descent. For each point of M above the base
there must be a common upper argument y whose predecessor set is no
larger. There is no elementary-submodel predicate among the hypotheses. -/
theorem hull_comparison {M N : Set (Point μ)} {f g : Point μ → Point μ → Point μ}
    (h : ∀ y x, x < y → #(Iio (f y x)) < #(Iio y) ∧ g y (f y x) = x)
    (hm : ∀ y ∈ M, ∀ x ∈ M, f y x ∈ M)
    (hn : ∀ y ∈ N, ∀ x ∈ N, g y x ∈ N)
    (hb : ∀ x, #(Iio x) < δ → x ∈ N)
    (hu : ∀ x ∈ M, δ ≤ #(Iio x) →
      ∃ y ∈ M ∩ N, x < y ∧ #(Iio y) ≤ #(Iio x)) :
    M ⊆ N := by
  intro x hx
  suffices ∀ ν : Cardinal.{u}, ∀ z ∈ M, #(Iio z) = ν → z ∈ N from this _ x hx rfl
  intro ν
  induction ν using Cardinal.lt_wf.induction with
  | ind ν ih =>
    rintro z hz rfl
    rcases lt_or_ge #(Iio z) δ with hlt | hle
    · exact hb z hlt
    obtain ⟨y,hy,hzy,hle'⟩ := hu z hz hle
    have he := h _ _ hzy
    have hmem := ih _ (he.1.trans_le hle') _ (hm y hy.1 z hz) rfl
    rw [← he.2]
    exact hn y hy.2 _ hmem

/-- The covering half of the characteristic-function argument. Only
successor cardinals strictly above δ, up to and including μ, are needed
as labels. The family covers by *one* block, not by countably many. -/
theorem AmpleCuts.cover {V : Set (Section a)} (hv : AmpleCuts a δ V)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hi : #I ≤ δ) (ha : ∀ i, δ < a i) (ht : δ ≤ μ) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, δ ≤ ν → ν < μ → Order.succ ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ #V ∧ (∀ C ∈ P, #C ≤ δ) ∧
      ∀ S : Set (Point μ), #S ≤ δ → ∃ C ∈ P, S ⊆ C := by
  classical
  obtain ⟨e₀,he₀⟩ := initial_chart ht
  choose e he using fun i => initial_chart (hb i)
  obtain ⟨f,g,hfg⟩ := descending_codes μ
  have path (c : V) : ∃ w : Point δ → Section a,
      (∃ r : Point δ → Section a, ∀ i, ContinuousCut (fun t => r t i) (c.val i)) →
      ∀ i, ContinuousCut (fun t => w t i) (c.val i) := by
    by_cases h : ∃ r : Point δ → Section a, ∀ i, ContinuousCut (fun t => r t i) (c.val i)
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨fun _ => c.val,fun he => (h he).elim⟩
  choose w hw using path
  let N (c : V) := pairHull g (range e₀ ∪ ⋃ i, range fun t => e i (w c t i))
  refine ⟨range N,mk_range_le,?_,?_⟩
  · rintro _ ⟨c,rfl⟩
    apply pairHull_size hd.aleph0_le
    exact (mk_union_le _ _).trans ((add_le_add (mk_range_le.trans_eq (mk_ord_toType _))
      (union_size hd.aleph0_le hi (fun _ => mk_range_le.trans_eq (mk_ord_toType _)))).trans_eq
        (add_eq_self hd.aleph0_le))
  intro S hs
  obtain ⟨c,r,M,hc,hcut,hS,hm,hmem,hlo⟩ := hv.capture hr hd hi ha
    (fun i => (e i).toEmbedding) f S hs
  let q : V := ⟨c,hc⟩
  refine ⟨N q,mem_range_self q,hS.trans (hull_comparison hfg hm
    (fun _ h _ h' => pairHull_closed h h') (δ := δ) ?_ ?_)⟩
  · exact fun x hx => subset_pairHull _ _ (.inl ((he₀ x).mpr hx))
  intro x hx hx'
  obtain ⟨i,hi⟩ := hall _ hx' (initial_small x)
  have ht' : #(Iio x) < a i := hi.symm ▸ Order.lt_succ _
  obtain ⟨z,hz⟩ := (he i x).mpr ht'
  have hz' : e i z ∈ M := hz.symm ▸ hx
  obtain ⟨t,u,hl,heq⟩ := (hcut i).common hd hu (hw q ⟨r,hcut⟩ i) (hlo i z hz')
  have hN : e i (r t i) ∈ N q := by
    rw [heq]
    exact subset_pairHull _ _ (.inr (mem_iUnion.mpr ⟨i,mem_range_self u⟩))
  refine ⟨e i (r t i),⟨hmem t i,hN⟩,hz ▸ (e i).strictMono hl,?_⟩
  have hsize := (he i _).mp (mem_range_self (r t i))
  exact Order.lt_succ_iff.mp (hsize.trans_eq hi)

/-- Recover one small block for every small target from a pointwise
cofinality bound on the indicated product. -/
theorem characteristic_blocks [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hi : #I < δ) (ha : ∀ i, δ < a i)
    (ht : δ ≤ μ) (hb : ∀ i, a i ≤ μ)
    (hall : ∀ ν, δ ≤ ν → ν < μ → Order.succ ν ∈ range a) :
    ∃ P : Set (Set (Point μ)), #P ≤ Order.cof (Section a) ∧ (∀ C ∈ P, #C ≤ δ) ∧
      ∀ S : Set (Point μ), #S ≤ δ → ∃ C ∈ P, S ⊆ C := by
  obtain ⟨V,hV,h⟩ := characteristic_cover hr hd hu hi ha
  rw [← hV]
  exact h.cover hr hd hu hi.le ha ht hb hall

end InfinitaryCombinatorics.PCF
