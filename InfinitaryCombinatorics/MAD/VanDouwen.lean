import InfinitaryCombinatorics.MAD.Bookkeeping

/-! Total functions meeting every infinite partial function, as in
Raghavan, arXiv:0711.4400, Definition 1. Use a reserve of continuum
many eventually different functions. Each task spends exactly one
reserve and leaves every unused reserve almost disjoint from the output. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

def ED (f g : ℕ → ℕ) := {n | f n = g n}.Finite

def VanDouwen (F : Set (ℕ → ℕ)) :=
  F.Pairwise ED ∧ ∀ s : Set ℕ, s.Infinite → ∀ f : ℕ → ℕ,
    ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite

theorem ED.symm {f g} (h : ED f g) : ED g f := h.subset (fun _ he => he.symm)

theorem ED.ne {f g} (h : ED f g) : f ≠ g := by
  rintro rfl
  exact (infinite_univ : (Set.univ : Set ℕ).Infinite) (h.subset fun _ _ => rfl)

/-- Encoding finite prefixes gives a reserve independently of any
cardinal hypothesis. -/
theorem ed_reserve : ∃ r : CIndex → ℕ → ℕ, ∀ i j, i ≠ j → ED (r i) (r j) := by
  classical
  have h : #CIndex ≤ #(ℕ → ℕ) := by
    simp only [CIndex,mk_ord_toType,mk_arrow,lift_id,mk_nat,aleph0_power_aleph0,le_refl]
  obtain ⟨e⟩ := (show Nonempty (CIndex ↪ (ℕ → ℕ)) from h)
  let p (i : CIndex) (n : ℕ) : Fin n → ℕ := fun k => e i k.val
  let enc (n : ℕ) : (Fin n → ℕ) ↪ ℕ := Classical.choice
    (show Nonempty ((Fin n → ℕ) ↪ ℕ) from
      (mk_le_aleph0_iff.mpr (inferInstance : Countable (Fin n → ℕ))).trans_eq mk_nat.symm)
  refine ⟨fun i n => enc n (p i n),fun i j hne => ?_⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp (e.injective.ne hne)
  apply (finite_le_nat k).subset
  intro n hn
  exact show n ≤ k from le_of_not_gt fun h => hk
    (congrFun ((enc n).injective hn) ⟨k,h⟩)

private abbrev Entry := CIndex × (ℕ → ℕ)
private abbrev Task := Set ℕ × (ℕ → ℕ)
private def Meets (t : Task) (g : ℕ → ℕ) := {n ∈ t.1 | t.2 n = g n}.Infinite

private def Spend (r : CIndex → ℕ → ℕ) (t : Task) (H : Set Entry) (x : Entry) :=
  x.1 ∉ Prod.fst '' H ∧
  (∀ j, j ∉ Prod.fst '' H → x.1 ≠ j → ED x.2 (r j)) ∧
  (∀ y ∈ H, ED y.2 (r x.1) → ED y.2 x.2) ∧
  (t.1.Infinite → Meets t x.2 ∨ ∃ y ∈ H, Meets t y.2)

private theorem spend (r : CIndex → ℕ → ℕ) (hr : ∀ i j, i ≠ j → ED (r i) (r j))
    (t : Task) (H : Set Entry) (hh : #H < 𝔠) : ∃ x, Spend r t H x := by
  classical
  have fresh : ∃ i, i ∉ Prod.fst '' H := by
    by_contra! hf
    have h : #(Prod.fst '' H) < 𝔠 := mk_image_le.trans_lt hh
    rw [eq_univ_of_forall hf,mk_univ] at h
    exact h.ne (mk_ord_toType _)
  obtain ⟨i,hi⟩ := fresh
  by_cases hold : ∃ y ∈ H, Meets t y.2
  · exact ⟨(i,r i),hi,fun j _ hn => hr _ _ hn,fun _ _ he => he,fun _ => Or.inr hold⟩
  by_cases hhit : ∃ j, j ∉ Prod.fst '' H ∧ Meets t (r j)
  · obtain ⟨j,hj,h⟩ := hhit
    exact ⟨(j,r j),hj,fun k _ hn => hr _ _ hn,fun _ _ he => he,fun _ => Or.inl h⟩
  let g (n) := if n ∈ t.1 then t.2 n else r i n
  have splice (f) (h : ¬ Meets t f) (hd : ED f (r i)) : ED f g := by
    apply ((not_infinite.mp h).union hd).subset
    intro n he
    change f n = g n at he
    unfold g at he
    split at he
    · exact Or.inl ⟨by assumption,he.symm⟩
    · exact Or.inr he
  refine ⟨(i,g),hi,fun j hj ne => (splice _ (fun h => hhit ⟨j,hj,h⟩) (hr i j ne).symm).symm,
    fun y hy => splice _ (fun h => hold ⟨y,hy,h⟩),fun ht => Or.inl ?_⟩
  exact ht.mono fun n hn => ⟨hn,by change t.2 n = g n; simp [g,hn]⟩

theorem exists_vanDouwen : ∃ F, VanDouwen F ∧ #F = 𝔠 := by
  classical
  obtain ⟨r,hr⟩ := ed_reserve
  have hT : #Task ≤ 𝔠 := by
    simp only [Task,mk_prod,lift_id,mk_set,mk_nat,mk_arrow,two_power_aleph0,
      aleph0_power_aleph0,mul_eq_self aleph0_lt_continuum.le,le_refl]
  obtain ⟨q,hq⟩ := continuum_schedule Task hT
  let hist (i : CIndex) (v : ∀ j, j < i → Entry) := range fun j : Iio i => v j.val j.property
  have sm (i v) : #(hist i v) < 𝔠 :=
    mk_range_le.trans_lt (show #(Iio i) < 𝔠 from lt_ord.mp (Ordinal.typein_lt_self i))
  let f : CIndex → Entry := wellFounded_lt.fix fun i v =>
    (spend r hr (q i) (hist i v) (sm i v)).choose
  let H (i : CIndex) := hist i (fun j _ => f j)
  have good (i) : Spend r (q i) (H i) (f i) := by
    have eq : f i = (spend r hr (q i) (H i) (sm i (fun j _ => f j))).choose :=
      WellFounded.fix_eq _ _ _
    rw [eq]
    exact (spend r hr _ _ (sm i (fun j _ => f j))).choose_spec
  have past (i j : CIndex) (h : i < j) : f i ∈ H j := mem_range_self (⟨i,h⟩ : Iio j)
  let g (i) := (f i).2
  have sep (i j : CIndex) (h : i < j) : ED (g i) (g j) := by
    apply (good j).2.2.1 _ (past i j h)
    apply (good i).2.1
    · rintro ⟨_,⟨k,rfl⟩,he⟩
      exact (good j).1 ⟨_,past k.val j (k.property.trans h),he⟩
    · exact fun he => (good j).1 ⟨_,past i j h,he⟩
  have ad (i j) (h : i ≠ j) : ED (g i) (g j) :=
    h.lt_or_gt.elim (sep i j) (fun e => (sep j i e).symm)
  have inj : Function.Injective g := fun i j he => Classical.byContradiction fun hn => (ad i j hn).ne he
  refine ⟨range g,⟨?_,fun s hs u => ?_⟩,(mk_range_eq g inj).trans (mk_ord_toType _)⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    exact ad i j (fun he => hn (congrArg g he))
  · obtain ⟨i,hi⟩ := hq (s,u)
    have ok := (good i).2.2.2
    rw [hi] at ok
    rcases ok hs with h | ⟨_,⟨j,rfl⟩,h⟩
    · exact ⟨_,mem_range_self i,h⟩
    · exact ⟨_,mem_range_self j.val,h⟩

end InfinitaryCombinatorics.MADTheory
