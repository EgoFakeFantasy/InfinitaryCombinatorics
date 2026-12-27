import Formalizations.MeetingMAD.Core
import Mathlib.Data.Nat.Find

namespace Formalizations.MeetingMAD

open Set

universe u
variable {α : Type u}

/-- Actual states satisfying all derivative caps. -/
def Safe (D : Bank α) (r : ℕ → Set α → ℕ) (c : ℕ → ℕ) (A : Bank α) : Prop :=
  Admissible D A ∧ ∀ j, TailBound r (bankDeriv D r c j A) (c j)

theorem safe_empty {D : Bank α} {r : ℕ → Set α → ℕ} {c}
    (h : EmptySurvives D r c) : Safe D r c (fun _ => ∅) :=
  ⟨fun _ => empty_subset _, h⟩

/-- Finite simultaneous tail bounds are obtained by literal finite maxima. -/
theorem finite_tail_bounds (P : ℕ → ℕ → Prop)
    (h : ∀ i, ∃ N, ∀ n ≥ N, P i n) :
    ∀ m, ∃ N, ∀ n ≥ N, ∀ i ≤ m, P i n := by
  intro m
  induction m with
  | zero =>
    obtain ⟨N,hN⟩ := h 0
    refine ⟨N,fun n hn i hi => ?_⟩
    have he : i = 0 := by omega
    simpa [he] using hN n hn
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨M,hM⟩ := h (m+1)
    refine ⟨max N M, fun n hn i hi => ?_⟩
    by_cases he : i = m+1
    · subst i
      exact hM n (by omega)
    · exact hN n (by omega) i (by omega)

/-- Every ascending countable sequence of safe states has a literal
diagonal safe upper state. No filter or forcing axiom is used. -/
theorem safe_chain_upper {D : Bank α} {r : ℕ → Set α → ℕ} {c}
    (A : ℕ → Bank α) (hs : ∀ m, Safe D r c (A m))
    (hchain : ∀ i m, i ≤ m → TailSubset (A i) (A m)) :
    ∃ U, Safe D r c U ∧ ∀ m, TailSubset (A m) U := by
  classical
  have ht (m : ℕ) :
      ∃ N, ∀ n ≥ N, ∀ i ≤ m,
        A i n ⊆ A m n ∧ r n (bankDeriv D r c i (A m) n) ≤ c i := by
    have hlocal : ∀ i, ∃ N, ∀ n ≥ N, i ≤ m →
      A i n ⊆ A m n ∧ r n (bankDeriv D r c i (A m) n) ≤ c i := by
      intro i
      by_cases hi : i ≤ m
      · obtain ⟨N,hN⟩ := hchain i m hi
        obtain ⟨M,hM⟩ := (hs m).2 i
        exact ⟨max N M,fun n hn _ => ⟨hN n (by omega),hM n (by omega)⟩⟩
      · exact ⟨0,fun _ _ h => (hi h).elim⟩
    obtain ⟨N,hN⟩ := finite_tail_bounds _ hlocal m
    exact ⟨N,fun n hn i hi => hN n hn i hi hi⟩
  choose N hN using ht
  let sel (n : ℕ) := Nat.findGreatest (fun m => N m ≤ n) n
  let U : Bank α := fun n => A (sel n) n
  have hsel (i n : ℕ) (hn : max i (N i) ≤ n) :
      i ≤ sel n ∧ N (sel n) ≤ n :=
    ⟨Nat.le_findGreatest (by omega) (by omega), Nat.findGreatest_spec (P := fun m => N m ≤ n) (m := i) (by omega) (by omega)⟩
  refine ⟨U,⟨fun n => (hs (sel n)).1 n, ?_⟩,?_⟩
  · intro j
    refine ⟨max j (N j), fun n hn => ?_⟩
    obtain ⟨hj,hn'⟩ := hsel j n hn
    exact (hN (sel n) n hn' j hj).2
  · intro i
    refine ⟨max i (N i), fun n hn => ?_⟩
    obtain ⟨hi,hn'⟩ := hsel i n hn
    exact (hN (sel n) n hn' i hi).1

def prefixUnion (A : ℕ → Bank α) : ℕ → Bank α
  | 0 => A 0
  | m+1 => fun n => prefixUnion A m n ∪ A (m+1) n

theorem subset_prefixUnion (A : ℕ → Bank α) {i m : ℕ} (h : i ≤ m) (n : ℕ) :
    A i n ⊆ prefixUnion A m n := by
  induction m with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact Subset.rfl
  | succ m ih =>
    by_cases he : i = m+1
    · subst i
      exact subset_union_right
    · exact (ih (by omega)).trans subset_union_left

theorem small_prefixUnion {r : ℕ → Set α → ℕ}
    (hunion : ∀ A B : Bank α, Small r A → Small r B → Small r (fun n => A n ∪ B n))
    (A : ℕ → Bank α) (hs : ∀ i, Small r (A i)) : ∀ m, Small r (prefixUnion A m) := by
  intro m
  induction m with
  | zero => exact hs 0
  | succ m ih => exact hunion _ _ ih (hs (m+1))

/-- The next-derivative exclusion permits one-point extensions across
arbitrarily many late blocks of any positive bank. -/
theorem safe_dense_hit {D : Bank α} {r : ℕ → Set α → ℕ} {c}
    (hr : ∀ n, Monotone (r n))
    (hunion : ∀ A B : Bank α, Small r A → Small r B → Small r (fun n => A n ∪ B n))
    {A R : Bank α} (hA : Safe D r c A) (hR : Admissible D R) (hp : Positive r R) :
    ∃ U, Safe D r c U ∧ TailSubset A U ∧ ¬ TailDisjoint R U := by
  classical
  let B : ℕ → Bank α := fun i => bankDeriv D r c (i+1) A
  have hb : ∀ i, Small r (B i) := fun i => ⟨c (i+1),hA.2 (i+1)⟩
  have hchoose (m N : ℕ) :
      ∃ n ≥ N, ∃ x, x ∈ R n ∧ x ∉ prefixUnion B m n := by
    obtain ⟨K,M,hM⟩ := small_prefixUnion hunion B hb m
    obtain ⟨n,hn,hbig⟩ := hp K (max M N)
    have hnsub : ¬R n ⊆ prefixUnion B m n := by
      intro hsub
      exact not_lt_of_ge (le_trans (hr n hsub) (hM n (by omega))) hbig
    obtain ⟨x,hx,hnot⟩ := Set.not_subset.mp hnsub
    exact ⟨n,by omega,x,hx,hnot⟩
  choose row hrow point hpoint havoid using hchoose
  let idx : ℕ → ℕ := Nat.rec (row 0 0) (fun m v => row (m+1) (v+1))
  let arg : ℕ → ℕ := fun m => match m with
    | 0 => 0
    | k+1 => idx k + 1
  let elem : ℕ → α := fun m => point m (arg m)
  have hidx (m : ℕ) : idx m = row m (arg m) := by cases m <;> rfl
  have hstrict : StrictMono idx := strictMono_nat_of_lt_succ (fun m => by
    rw [hidx (m+1)]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hrow (m+1) (arg (m+1))))
  have helem (m : ℕ) : elem m ∈ R (idx m) ∧ elem m ∉ prefixUnion B m (idx m) := by
    rw [hidx]
    exact ⟨hpoint m (arg m),havoid m (arg m)⟩
  let U : Bank α := fun n => A n ∪ {x | ∃ m, idx m = n ∧ elem m = x}
  have hU (m : ℕ) : U (idx m) = insert (elem m) (A (idx m)) := by
    ext x
    constructor
    · rintro (hx | ⟨k,hk,rfl⟩)
      · exact mem_insert_of_mem _ hx
      · have hkm : k = m := hstrict.injective hk
        subst k
        exact mem_insert _ _
    · intro hx
      rcases mem_insert_iff.mp hx with rfl | hx
      · exact Or.inr ⟨m,rfl,rfl⟩
      · exact Or.inl hx
  refine ⟨U,⟨?_,?_⟩,⟨0,fun _ _ => subset_union_left⟩,?_⟩
  · intro n x hx
    rcases hx with hx | ⟨m,hm,rfl⟩
    · exact hA.1 n hx
    · rw [← hm]
      exact hR _ (helem m).1
  · intro j
    obtain ⟨N,hN⟩ := hA.2 j
    refine ⟨max N (idx j),fun n hn => ?_⟩
    change r n (derivative (D n) (r n) c j (U n)) ≤ c j
    rcases Classical.em (∃ m : ℕ, idx m = n) with hhit | hhit
    · obtain ⟨m,rfl⟩ := hhit
      have hjm : j ≤ m := by
        by_contra! hh
        exact (not_lt_of_ge (show idx j ≤ idx m by omega)) (hstrict hh)
      have hnot : elem m ∉ B j (idx m) :=
        fun hx => (helem m).2 (subset_prefixUnion B hjm _ hx)
      change r (idx m) (derivative (D (idx m)) (r (idx m)) c j (U (idx m))) ≤ c j
      rw [hU]
      exact derivative_add_preserves (hR _ (helem m).1) hnot
    · have hsame : U n = A n := by
        ext x
        constructor
        · rintro (hx | ⟨m,hm,_⟩)
          · exact hx
          · exact (hhit ⟨m,hm⟩).elim
        · exact Or.inl
      change r n (derivative (D n) (r n) c j (U n)) ≤ c j
      rw [hsame]
      exact hN n (by omega)
  · rintro ⟨N,hN⟩
    have hle : N ≤ idx N := hstrict.id_le N
    have hx : elem N ∈ U (idx N) := by rw [hU]; exact mem_insert _ _
    exact Set.disjoint_left.mp (hN _ hle) (helem N).1 hx

end Formalizations.MeetingMAD