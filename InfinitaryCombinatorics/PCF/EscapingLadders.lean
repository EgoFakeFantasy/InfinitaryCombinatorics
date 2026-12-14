import InfinitaryCombinatorics.PCF.EscapingRows

/-!
# The other obstruction to gluing exact bounds

Lambie-Hanson, *Good and bad points in scales*, §7, Lemma 7.8.
Here the locally exact constant is an upper bound everywhere.
We use coherent delays on the countable predecessor sets of ω₁
instead of recursively thinning a triangular array of infinite sets.
-/

namespace InfinitaryCombinatorics.PCF
namespace OrdinalProduct
open Cardinal Set PcfProject Invariants
variable {A : ℕ → Set ℕ} {B : Set ℕ} {X : Type} [LinearOrder X]

/-- Each row has only finitely many active predecessors at each
finite time. When going to a later row, delays on an earlier
predecessor set can drop only at finitely many indices. -/
structure Delays (p : X → X → ℕ) : Prop where
  thin : ∀ y k, {x | x < y ∧ p y x < k}.Finite
  coherent : ∀ ⦃y z⦄, y < z → {x | x < y ∧ p z x < p y x}.Finite

theorem delays_exist [WellFoundedLT X] (hc : ∀ y : X, #(Iio y) ≤ ℵ₀) :
    ∃ p : X → X → ℕ, Delays p := by
  classical
  have step (y : X) (f : ∀ x, x < y → X → ℕ) :
      ∃ g : X → ℕ, (∀ k, {x | x < y ∧ g x < k}.Finite) ∧
        ∀ x (h : x < y), {a | a < x ∧ g a < f x h a}.Finite := by
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((hc y).trans_eq mk_nat.symm)
    have fin (k : ℕ) : {x : Iio y | e x < k}.Finite :=
      (finite_lt_nat k).preimage e.injective.injOn
    have pick (a : Iio y) : ∃ m : ℕ, e a ≤ m ∧
        ∀ x : Iio y, e x ≤ e a → f x.val x.property a.val ≤ m := by
      obtain ⟨k,hk⟩ := ((fin (e a+1)).image fun x : Iio y => f x.val x.property a.val).exists_le
      exact ⟨max (e a) k,le_max_left ..,fun x h =>
        (hk _ ⟨x,Nat.lt_succ_of_le h,rfl⟩).trans (le_max_right ..)⟩
    choose q hq hq' using pick
    let g (a : X) := if h : a < y then q ⟨a,h⟩ else 0
    refine ⟨g,fun k => ((fin k).image Subtype.val).subset ?_,fun x hx =>
      ((fin (e ⟨x,hx⟩)).image Subtype.val).subset ?_⟩
    · rintro a ⟨h,h'⟩
      refine ⟨⟨a,h⟩,(hq _).trans_lt ?_,rfl⟩
      simpa only [g,dif_pos h] using h'
    rintro a ⟨h,h'⟩
    refine ⟨⟨a,h.trans hx⟩,?_,rfl⟩
    change e ⟨a,h.trans hx⟩ < e ⟨x,hx⟩
    refine lt_of_not_ge fun he => ?_
    apply h'.not_ge
    simpa only [g,dif_pos (h.trans hx)] using hq' ⟨a,h.trans hx⟩ ⟨x,hx⟩ he
  let p : X → X → ℕ := WellFounded.fix wellFounded_lt (fun y f => (step y f).choose)
  have eq (y) : p y = (step y (fun x _ => p x)).choose := WellFounded.fix_eq _ _ _
  refine ⟨p,fun y => ?_,fun {y z} h => ?_⟩
  · rw [eq y]
    exact (step y _).choose_spec.1
  rw [eq z]
  exact (step z (fun x _ => p x)).choose_spec.2 y h

/-- Rank an index by the first active predecessor to mark it.
Before any predecessor marks it its rank is the row index itself. -/
structure DelayedRanks (v : X → ℕ → ℕ) (r : X → ℕ → X) : Prop where
  monotone : ∀ ⦃y z⦄, y < z → {i | r z i < r y i}.Finite
  bound : ∀ y i, r y i ≤ y
  marks : ∀ ⦃x y⦄, x < y → ∃ k, ∀ n ≥ k, r y (v x n) ≤ x

theorem delays_rank [WellFoundedLT X] {p : X → X → ℕ} (hp : Delays p)
    (ha : Monotone A) {v : X → ℕ → ℕ} (hv : ∀ x n, v x n ∉ A n) :
    ∃ r, DelayedRanks v r ∧ ∀ y k, {i | r y i ≠ y ∧ i ∈ A k}.Finite := by
  let U (y : X) (i : ℕ) := insert y {x | x < y ∧ ∃ n, p y x ≤ n ∧ v x n = i}
  have top (y i) : y ∈ U y i := mem_insert _ _
  let r (y : X) (i) := wellFounded_lt.min (U y i) ⟨y,top y i⟩
  have mem (y i) : r y i ∈ U y i := wellFounded_lt.min_mem _ _
  have le (y i x) (h : x ∈ U y i) : r y i ≤ x := wellFounded_lt.min_le h
  refine ⟨r,⟨?_,fun y i => le _ _ _ (top y i),?_⟩,?_⟩
  · intro y z h
    apply ((hp.coherent h).biUnion (fun x _ => (finite_lt_nat (p y x)).image (v x))).subset
    intro i hi
    change r z i < r y i at hi
    have ht := hi.trans_le (le _ _ _ (top y i))
    rcases mem z i with he|⟨_,n,hn,hn'⟩
    · exact False.elim ((ht.trans h).ne he)
    have hn'' : n < p y (r z i) := lt_of_not_ge fun hl =>
      hi.not_ge (le y i _ (.inr ⟨ht,n,hl,hn'⟩))
    exact mem_iUnion₂.mpr ⟨r z i,⟨ht,hn.trans_lt hn''⟩,n,hn'',hn'⟩
  · intro x y h
    exact ⟨p y x,fun n hn => le y _ x (.inr ⟨h,n,hn,rfl⟩)⟩
  intro y k
  apply ((hp.thin y k).biUnion (fun x _ => (finite_lt_nat k).image (v x))).subset
  rintro i ⟨hne,hi⟩
  rcases mem y i with he|⟨hx,n,hn,hn'⟩
  · exact False.elim (hne he)
  have hn'' : n < k := lt_of_not_ge fun h => hv (r y i) n (hn'.symm ▸ ha h hi)
  exact mem_iUnion₂.mpr ⟨r y i,⟨hx,hn.trans_lt hn''⟩,n,hn'',hn'⟩

/-- A dominating family chooses one point high up in every new
piece. For every common cover one whole row eventually lands in it. -/
theorem dominating_marks (hd : ∀ n, (A (n+1) \ A n).Infinite)
    (h : dominatingNumber = ℵ₁) :
    ∃ v : Point (ℵ₁ : Cardinal.{0}) → ℕ → ℕ, (∀ x n, v x n ∉ A n) ∧ (∀ x n, n ≤ v x n) ∧
      ∀ B : Set ℕ, (∀ n, (A n \ B).Finite) → ∃ x k, ∀ n ≥ k, v x n ∈ B := by
  obtain ⟨D,hD,hs⟩ := exists_minimum_dominating
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType _).trans (hs.trans h).symm)
  choose v hv hu using fun x n => infinite_tail_point (hd n) (max n ((e x).val n))
  refine ⟨v,fun x n => (hv x n).2,fun x n => (le_max_left ..).trans (hu x n),fun B hb => ?_⟩
  choose m hm using fun n => (hb (n+1)).exists_le
  obtain ⟨d,hd',k,hk⟩ := hD (fun n => m n + 1)
  obtain ⟨x,hx⟩ := e.surjective ⟨d,hd'⟩
  refine ⟨x,k,fun n hn => ?_⟩
  by_contra hB
  have ht := (le_max_right ..).trans (hu x n)
  rw [hx] at ht
  exact (Nat.not_succ_le_self _) (((hk n hn).trans ht).trans (hm n _ ⟨(hv x n).1,hB⟩))

/-- Code the rows as pairs of ordinals in ω₁ · ω₁. -/
noncomputable def blockStart (x : Point (ℵ₁ : Cardinal.{0})) : Ordinal.{0} :=
  (ℵ₁).ord * (Ordinal.ToType.mk.symm x).val

noncomputable def blockEntry (x y : Point (ℵ₁ : Cardinal.{0})) : Ordinal.{0} :=
  blockStart x + (Ordinal.ToType.mk.symm y).val

theorem block_ladder :
    UniformLadder (fun _ : ℕ => (ℵ₁).ord * (ℵ₁).ord)
      (fun x _ => blockStart x) := by
  have hn := Ordinal.isNormal_mul_right (ord_pos.mpr (aleph_pos (1 : Ordinal.{0})))
  refine ⟨fun _ _ _ h => hn.strictMono (Ordinal.ToType.mk.symm.strictMono h),
    fun x _ => hn.strictMono (Ordinal.ToType.mk.symm x).property,?_⟩
  intro i ξ h
  obtain ⟨a,ha,ha'⟩ := (hn.lt_iff_exists_lt (isSuccLimit_ord aleph0_lt_aleph_one.le)).mp h
  exact ⟨Ordinal.ToType.mk ⟨a,ha⟩,by simpa only [blockStart,OrderIso.symm_apply_apply]⟩

theorem blockEntry_lt {x z : Point (ℵ₁ : Cardinal.{0})} (h : x < z) (y : Point (ℵ₁ : Cardinal.{0})) :
    blockEntry x y < blockStart z := by
  have h' : (Ordinal.ToType.mk.symm x).val < (Ordinal.ToType.mk.symm z).val :=
    Ordinal.ToType.mk.symm.strictMono h
  have hn := Ordinal.isNormal_mul_right (ord_pos.mpr (aleph_pos (1 : Ordinal.{0})))
  have hm := hn.monotone (Order.succ_le_of_lt h')
  rw [Ordinal.mul_succ] at hm
  exact (add_lt_add_right (Ordinal.ToType.mk.symm y).property _).trans_le hm

theorem blockEntry_lt_top (x y : Point (ℵ₁ : Cardinal.{0})) :
    blockEntry x y < (ℵ₁).ord * (ℵ₁).ord := by
  letI := Cardinal.noMaxOrder (aleph0_lt_aleph_one.{0}.le)
  obtain ⟨z,hz⟩ := exists_gt x
  exact (blockEntry_lt hz y).trans (block_ladder.below z 0)

theorem blockEntry_lt_of_le {x x' y y' : Point (ℵ₁ : Cardinal.{0})} (hx : x ≤ x') (hy : y < y') :
    blockEntry x y < blockEntry x' y' := by
  rcases hx.eq_or_lt with rfl|h
  · have ht : (Ordinal.ToType.mk.symm y).val < (Ordinal.ToType.mk.symm y').val :=
      Ordinal.ToType.mk.symm.strictMono hy
    exact add_lt_add_right ht _
  exact (blockEntry_lt h y).trans_le le_self_add

theorem block_cof : ((ℵ₁ : Cardinal.{0}).ord * (ℵ₁).ord).cof = ℵ₁ := by
  rw [Ordinal.cof_mul (ord_pos.mpr (aleph_pos _)).ne'
    (isSuccLimit_ord aleph0_lt_aleph_one.le).2,isRegular_aleph_one.cof_ord]

/-- The delayed rank controls the first component of each entry.
Its marks remain low even if the second component grows arbitrarily. -/
theorem DelayedRanks.escape {v : Point (ℵ₁ : Cardinal.{0}) → ℕ → ℕ} {r}
    (hr : DelayedRanks v r) (haveHeight : ∀ x n, n ≤ v x n)
    {x k} (hb : ∀ n ≥ k, v x n ∈ B) :
    ∃ z, ∀ y, ¬ LtMod (onSet B) (fun _ => blockStart z)
      (fun i => blockEntry (r y i) y) := by
  letI := Cardinal.noMaxOrder (aleph0_lt_aleph_one.{0}.le)
  obtain ⟨z,hz⟩ := exists_gt x
  refine ⟨z,fun y hy => ?_⟩
  obtain ⟨m,hm⟩ := onSet_eventually_iff.mp hy
  have hl : ∃ t, ∀ n ≥ t, r y (v x n) ≤ x := by
    rcases le_or_gt y x with h|h
    · exact ⟨0,fun n _ => (hr.bound _ _).trans h⟩
    exact hr.marks h
  obtain ⟨t,ht⟩ := hl
  let n := max (max m k) t
  have hn : m ≤ n := (le_max_left ..).trans (le_max_left ..)
  have hn' : k ≤ n := (le_max_right ..).trans (le_max_left ..)
  exact (blockEntry_lt ((ht n (le_max_right ..)).trans_lt hz) y).not_gt
    (hm (v x n) (hn.trans (haveHeight _ _)) (hb n hn'))

/-- Restrict a common cover to the agreement set of two candidates
that agree modulo finite on each piece. -/
theorem cover_agreement {g t : ℕ → Ordinal.{0}} (hb : ∀ n, (A n \ B).Finite)
    (h : ∀ n, (onSet (A n)).Eventually fun i => t i = g i) (n) :
    (A n \ (B ∩ {i | t i = g i})).Finite := by
  have he : Set.Finite {i | ¬ t i = g i ∧ i ∈ A n} := h n
  apply ((hb n).union he).subset
  rintro i ⟨hi,hi'⟩
  by_cases hiB : i ∈ B
  · exact Or.inr ⟨fun H => hi' ⟨hiB,H⟩,hi⟩
  exact Or.inl ⟨hi,hiB⟩

/-- Second obstruction on every common mod-finite cover. The same
global upper bound is locally exact; no cover admits an exact bound. -/
theorem escaping_ladders (ha : Monotone A) (hd : ∀ n, (A (n+1) \ A n).Infinite)
    (h : dominatingNumber = ℵ₁) :
    ∃ f : Point ℵ₁ → ℕ → Ordinal.{0}, Increasing (onSet univ) f ∧
      Upper (onSet univ) f (fun _ => (ℵ₁).ord * (ℵ₁).ord) ∧
      (∀ n, UniformExact (A n) f (fun _ => (ℵ₁).ord * (ℵ₁).ord) ℵ₁) ∧
      ∀ B : Set ℕ, (∀ n, (A n \ B).Finite) →
        (∃ z, ∀ x, ¬ LtMod (onSet B) (fun _ => blockStart z) (f x)) ∧
        ¬ ∃ g, ExactUpper (onSet B) f g := by
  letI := point_nonempty isRegular_aleph_one.{0}
  letI := Cardinal.noMaxOrder (aleph0_lt_aleph_one.{0}.le)
  obtain ⟨v,hv,hh,hB⟩ := dominating_marks hd h
  obtain ⟨p,hp⟩ := delays_exist (X := Point (ℵ₁ : Cardinal.{0}))
    (fun x => lt_aleph_one_iff.mp (initial_small x))
  obtain ⟨r,hr,hr'⟩ := delays_rank hp ha hv
  let f (y : Point (ℵ₁ : Cardinal.{0})) (i) := blockEntry (r y i) y
  let g := fun _ : ℕ => (ℵ₁ : Cardinal.{0}).ord * (ℵ₁).ord
  have inc : Increasing (onSet univ) f := by
    intro x y hxy
    apply (hr.monotone hxy).subset
    rintro i ⟨hi,-⟩
    exact lt_of_not_ge fun hle => hi (blockEntry_lt_of_le hle hxy)
  have localE (n) : ExactUpper (onSet (A n)) f g := by
    refine ⟨fun y => (onSet _).eventually_of_forall fun i => blockEntry_lt_top _ _,?_⟩
    intro t ht
    obtain ⟨x,hx⟩ := block_ladder.bound isRegular_aleph_one
      (mk_nat.trans_lt aleph0_lt_aleph_one) t
    have loc : (onSet (A n)).Eventually fun i => r x i = x := hr' x n
    refine ⟨x,(onSet _).eventually_mono ((onSet _).eventually_and ht loc) ?_⟩
    intro i hi
    unfold f
    rw [hi.2]
    exact (hx i hi.1).trans_le le_self_add
  have fail (B : Set ℕ) (hb : ∀ n, (A n \ B).Finite) :
      ∃ z, ∀ x, ¬ LtMod (onSet B) (fun _ => blockStart z) (f x) := by
    obtain ⟨x,k,hk⟩ := hB B hb
    exact hr.escape hh hk
  refine ⟨f,inc,fun y => (onSet _).eventually_of_forall fun i => blockEntry_lt_top _ _,
    fun n => ⟨localE n,fun _ _ => block_cof⟩,fun B hb => ⟨fail B hb,?_⟩⟩
  rintro ⟨t,ht⟩
  let S := B ∩ {i | t i = g i}
  have hs : ∀ n, (A n \ S).Finite :=
    cover_agreement hb (fun n => (ht.mono (onSet_anti_modFin (hb n))).unique (localE n))
  obtain ⟨z,hz⟩ := fail S hs
  have he := ht.mono (onSet_anti (show S ⊆ B from inter_subset_left))
  have hz' : LtMod (onSet S) (fun _ => blockStart z) t := by
    exact onSet_eventually_iff.mpr ⟨0,fun i _ hi =>
      (block_ladder.below z i).trans_eq (show t i = g i from hi.2).symm⟩
  obtain ⟨x,hx⟩ := he.2 _ hz'
  exact hz x hx

/-- Lemma 7.8, even for any choice of locally correct bound and
any uniform ladder into it. The escaping index can depend on the
given diagonal, but not on the row it is compared with. -/
theorem escaping_ladders_diagonal (ha : Monotone A)
    (hd : ∀ n, (A (n+1) \ A n).Infinite) (h : dominatingNumber = ℵ₁) :
    ∃ f : Point ℵ₁ → ℕ → Ordinal.{0}, Increasing (onSet univ) f ∧
      (∃ g, Upper (onSet univ) f g ∧ ∀ n, UniformExact (A n) f g ℵ₁) ∧
      ∀ g (q : Point ℵ₁ → ℕ → Ordinal.{0}), (∀ n, ExactUpper (onSet (A n)) f g) →
        UniformLadder g q → ∀ σ, ∃ z, ∀ x, ¬ LtMod (onSet (diagonalSet A σ)) (q z) (f x) := by
  letI := point_nonempty isRegular_aleph_one.{0}
  obtain ⟨f,hf,hu,he,hn⟩ := escaping_ladders ha hd h
  refine ⟨f,hf,⟨_,hu,he⟩,fun g q hg hq σ => ?_⟩
  let t := (ℵ₁ : Cardinal.{0}).ord * (ℵ₁).ord
  let S := diagonalSet A σ ∩ {i | g i = t}
  have hs : ∀ n, (A n \ S).Finite :=
    cover_agreement (diagonalSet_covers A σ) (fun n => (hg n).unique (he n).1)
  obtain ⟨z,hz⟩ := (hn S hs).1
  obtain ⟨y,hy⟩ := hq.bound isRegular_aleph_one (mk_nat.trans_lt aleph0_lt_aleph_one)
    (fun _ => blockStart z)
  refine ⟨y,fun x hx => hz x ?_⟩
  obtain ⟨k,hk⟩ := onSet_eventually_iff.mp hx
  exact onSet_eventually_iff.mpr ⟨k,fun i hi hS =>
    (hy i ((block_ladder.below z i).trans_eq (show g i = t from hS.2).symm)).trans
      (hk i hi hS.1)⟩

end OrdinalProduct
end InfinitaryCombinatorics.PCF
