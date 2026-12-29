import InfinitaryCombinatorics.MAD.WeightUniformity
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat

/-!
# Necessary size tests for weighted-width reductions

Fix a block on the domain of the map. If every short-weight block on
the other side fits in r unit layers, r tests handle all their points
simultaneously. A further test controls points on the remaining blocks.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set

variable {C : ℕ → Set ℕ} {h : ℕ → ℕ} {t r N : ℕ}

theorem inject_rectangle {A B : Set ℕ} {m : ℕ} (fa : A.Finite) (fb : B.Finite)
    (le : A.ncard ≤ B.ncard * m) :
    ∃ e : ℕ → ℕ × ℕ, A ⊆ e ⁻¹' (B ×ˢ Iio m) ∧ InjOn e A := by
  apply fa.exists_injOn_of_encard_le
  rw [← fa.cast_ncard_eq,← (fb.prod (finite_Iio _)).cast_ncard_eq,Nat.cast_le,
    ncard_prod,ncard_Iio_nat]
  exact le

/-- A single family of r sets handles all the relevant blocks. -/
theorem unit_cover (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (cap : ∀ n ≥ N, h n ≤ t → (C n).ncard ≤ r * h n) :
    ∃ X : ℕ → Set ℕ, (∀ i n, (X i ∩ C n).ncard ≤ h n) ∧
      ∀ n ≥ N, h n ≤ t → ∀ x ∈ C n, ∃ i < r, x ∈ X i := by
  classical
  have get (n) : ∃ e : ℕ → ℕ × ℕ, N ≤ n → h n ≤ t →
      C n ⊆ e ⁻¹' (Iio r ×ˢ Iio (h n)) ∧ InjOn e (C n) := by
    by_cases good : N ≤ n ∧ h n ≤ t
    · obtain ⟨e,u,v⟩ := inject_rectangle (m := h n) (hc n) (finite_Iio r)
        (by rw [ncard_Iio_nat]; exact cap n good.1 good.2)
      exact ⟨e,fun _ _ => ⟨u,v⟩⟩
    exact ⟨fun _ => (0,0),fun a b => (good ⟨a,b⟩).elim⟩
  choose e good using get
  let X (i : ℕ) := {x | ∃ n ≥ N, h n ≤ t ∧ x ∈ C n ∧ (e n x).1 = i}
  refine ⟨X,?_,fun n big small x m =>
    ⟨(e n x).1,((good n big small).1 m).1,n,big,small,m,rfl⟩⟩
  intro i n
  have info {x} (m : x ∈ X i ∩ C n) : N ≤ n ∧ h n ≤ t ∧ (e n x).1 = i := by
    obtain ⟨p,above,small,mem,eq⟩ := m.1
    have same : p = n := by_contra fun ne => disjoint_left.mp (disj ne) mem m.2
    subst p
    exact ⟨above,small,eq⟩
  have maps (x) (m : x ∈ X i ∩ C n) : (e n x).2 ∈ Iio (h n) :=
    ((good n (info m).1 (info m).2.1).1 m.2).2
  have inj : InjOn (fun x => (e n x).2) (X i ∩ C n) := by
    intro a ha b hb eq
    apply (good n (info ha).1 (info ha).2.1).2 ha.2 hb.2
    exact Prod.ext ((info ha).2.2.trans (info hb).2.2.symm) eq
  exact (ncard_le_ncard_of_injOn _ maps inj (finite_Iio _)).trans_eq (ncard_Iio_nat _)

/-- The part outside all blocks with allowance at most t costs at
most t points. Any t+1 of them would give a single unit test. -/
theorem outside_bound {A : Set ℕ} {f : ℕ → ℕ}
    (test : ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) → (f ⁻¹' s ∩ A).ncard ≤ t)
    {R : Set ℕ} (sub : R ⊆ A) (avoid : ∀ x ∈ R, ∀ n, f x ∈ C n → t < h n)
    (fin : A.Finite) : R.ncard ≤ t := by
  by_contra! big
  obtain ⟨F,inc,ff,card⟩ := exists_subset_ncard_eq (Nat.succ_le_of_lt big)
  have unit (n) : (f '' F ∩ C n).ncard ≤ h n := by
    rcases (f '' F ∩ C n).eq_empty_or_nonempty with eq|⟨_,⟨x,hx,rfl⟩,m⟩
    · simp [eq]
    exact (ncard_le_ncard inter_subset_left (ff.image f)).trans
      ((ncard_image_le ff).trans (card.trans_le (avoid x (inc hx) n m)))
  have subset : F ⊆ f ⁻¹' (f '' F) ∩ A := fun x hx => ⟨mem_image_of_mem f hx,sub (inc hx)⟩
  exact (Nat.not_succ_le_self t) (card.ge.trans ((ncard_le_ncard subset
    (fin.subset inter_subset_right)).trans (test _ unit)))

/-- The block test, including the freedom to discard an initial segment
avoided by the map. -/
theorem size_test (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    {A : Set ℕ} (fin : A.Finite) {f : ℕ → ℕ}
    (test : ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) → (f ⁻¹' s ∩ A).ncard ≤ t)
    (late : ∀ x ∈ A, ∀ n, f x ∈ C n → N ≤ n)
    (big : (r+1) * t < A.ncard) :
    ∃ n ≥ N, h n ≤ t ∧ r * h n < (C n).ncard := by
  by_contra! bad
  obtain ⟨X,cap,cover⟩ := unit_cover hc disj bad
  let S (i : ℕ) := f ⁻¹' X i ∩ A
  let B := ⋃ i ∈ Finset.range r, S i
  have finB : B.Finite := fin.subset (iUnion₂_subset fun _ _ => inter_subset_right)
  have num : B.ncard ≤ r * t := by
    apply ((Finset.range r).set_ncard_biUnion_le S).trans
    exact (Finset.sum_le_sum (fun i _ => test _ (cap i))).trans
      (by simp [Finset.sum_const])
  have rest : (A \ B).ncard ≤ t := by
    apply outside_bound test sdiff_subset _ fin
    intro x hx n mem
    by_contra! small
    obtain ⟨i,lt,hi⟩ := cover n (late x hx.1 n mem) small (f x) mem
    exact hx.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr lt,hi,hx.1⟩)
  apply big.not_ge
  have sub : A ⊆ B ∪ (A \ B) := fun _ m => or_iff_not_imp_left.mpr fun o => ⟨m,o⟩
  rw [add_mul,one_mul]
  exact (ncard_le_ncard sub (finB.union fin.sdiff)).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add num rest))

end InfinitaryCombinatorics.SetIdeal.weightedWidth
