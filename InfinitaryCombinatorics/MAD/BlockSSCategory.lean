import InfinitaryCombinatorics.MAD.BlockSS
import InfinitaryCombinatorics.MAD.StrongTightBounds
import InfinitaryCombinatorics.Invariants.Category

/-!
# Thinning a positive finite family by one real

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 61.
A concrete Cantor-space version of the countable-poset proof: code an
entire finite row between consecutive markers, and exclude one meagre
set per finite subfamily. The finite errors in the ideal are handled
by requiring good markers beyond every prescribed bound.
-/

namespace InfinitaryCombinatorics.MADTheory

open Set SetIdeal Cardinal Invariants Invariants.Cichon

variable {A : Set (Set ℕ)}

/-- An inclusion-cofinal increasing list, not just cofinal mod finite. -/
theorem countable_parents (hc : A.Countable) :
    ∃ B : ℕ → Set ℕ, Monotone B ∧ (∀ n, InIdeal A (B n)) ∧
      ∀ t, InIdeal A t → ∃ n, t ⊆ B n := by
  classical
  haveI : Countable A := hc.to_subtype
  obtain ⟨q,hq⟩ := exists_surjective_nat (Finset A × ℕ)
  let D n := finiteParents (q n).1 ∪ Iic (q n).2
  have hm n : InIdeal A (D n) := (finiteParents_small _).union
    (inIdeal_of_finite _ (finite_le_nat _))
  let B (n : ℕ) := ⋃ i ∈ Iic n, D i
  have mono : Monotone B := fun _ _ l _ m => by
    obtain ⟨i,p,t⟩ := mem_iUnion₂.mp m
    exact mem_iUnion₂.mpr ⟨i,le_trans p l,t⟩
  have sm (T : Set ℕ) (f : T.Finite) : InIdeal A (⋃ i ∈ T, D i) := by
    induction T, f using Set.Finite.induction_on with
    | empty => simpa using inIdeal_of_finite A (finite_empty (α := ℕ))
    | @insert i T _ _ ih =>
      rw [biUnion_insert]
      exact (hm i).union ih
  refine ⟨B,mono,fun _ => sm _ (finite_le_nat _),?_⟩
  intro t h
  obtain ⟨F,p⟩ := finiteParents_cofinal h
  obtain ⟨N,b⟩ := (show (t \ finiteParents F).Finite from p).bddAbove
  obtain ⟨j,e⟩ := hq (F,N)
  refine ⟨j,?_⟩
  intro x hx
  refine mem_iUnion₂.mpr ⟨j,mem_Iic.mpr le_rfl,?_⟩
  unfold D
  rw [e]
  exact or_iff_not_imp_left.mpr fun m => b ⟨hx,m⟩

private def stopAt (e : Finset ℕ → ℕ) (n : ℕ) (s : Finset ℕ) : ℕ :=
  n + Nat.pair (e s) (s.sup id) + 1

private theorem stop_high {e : Finset ℕ → ℕ} {n : ℕ} {s : Finset ℕ}
    {k : ℕ} (m : k ∈ s) : k < stopAt e n s :=
  Nat.lt_succ_of_le (((show k ≤ s.sup id from Finset.le_sup (f := id) m).trans
    (Nat.right_le_pair _ _)).trans (Nat.le_add_left _ _))

private def markers (x : Real₂) (i j : ℕ) : Prop :=
  x i = true ∧ x j = true ∧ ∀ t, i < t → t < j → x t = false

private theorem stop_unique {e : Finset ℕ → ℕ} (inj : Function.Injective e)
    {x : Real₂} {n : ℕ} {s t : Finset ℕ}
    (u : markers x n (stopAt e n s)) (v : markers x n (stopAt e n t)) : s = t := by
  have g (b) : n < stopAt e n b := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  rcases lt_trichotomy (stopAt e n s) (stopAt e n t) with l | a | l
  · have f := u.2.1.symm.trans (v.2.2 _ (g _) l)
    cases f
  · exact inj (Nat.pair_eq_pair.mp (Nat.add_left_cancel (Nat.succ.inj a))).1
  have f := v.2.1.symm.trans (u.2.2 _ (g _) l)
  cases f

/-- The thinning need not preserve every row, but it preserves positivity
against all old small sets. No maximality is needed for this step. -/
theorem thin_positive_blocks (ha : A.Infinite) (hc : #A < covering category)
    {F : Set (Set ℕ)} (hp : FinPositive (generatedIdeal A) F) :
    ∃ b : ℕ → Set ℕ, BlockSeq b ∧ range b ⊆ F ∧
      FinPositive (generatedIdeal A) (range b) := by
  classical
  letI : Infinite A := ha.to_subtype
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat (Finset ℕ)
  have ex (i : Finset A) (n : ℕ) :
      ∃ s : Finset ℕ, (s : Set ℕ) ∈ F ∧ Disjoint (s : Set ℕ) (finiteParents i) ∧
        ∀ k ∈ s, n < k := by
    obtain ⟨s,m,h⟩ := hp.2 (finiteParents i ∪ Iic n)
      ((finiteParents_small i).union (inIdeal_of_finite A (finite_le_nat _)))
    have f := (hp.1 _ m).1
    refine ⟨f.toFinset,by simpa using m,by simpa using h.mono_right subset_union_left,
      fun k mk => lt_of_not_ge (fun l => disjoint_left.mp h (f.mem_toFinset.mp mk) (Or.inr l))⟩
  choose s mf avoidF high using ex
  let k (i : Finset A) (n : ℕ) := stopAt e n (s i n)
  let v (i : Finset A) (n t : ℕ) := decide (t = n ∨ t = k i n)
  let D (i : Finset A) := Invariants.Cichon.avoid (v i) (k i)
  obtain ⟨x,good⟩ : ∃ x, x ∉ ⋃₀ range D := by
    by_contra! all
    have cov : Cover category (range D) :=
      ⟨forall_mem_range.mpr (fun i => avoid_small _ _),eq_univ_of_forall all⟩
    exact hc.not_ge ((minimumSize_le cov).trans (mk_range_le.trans_eq (mk_finset_of_infinite A)))
  have freq (i : Finset A) (N : ℕ) : ∃ n ≥ N, markers x n (k i n) := by
    have u : x ∉ D i := fun m => good ⟨_,mem_range_self i,m⟩
    change ¬ ∃ N, ∀ n ≥ N, ¬ Hit x (v i n) n (k i n) at u
    push Not at u
    obtain ⟨n,hn,g⟩ := u N
    have le : n ≤ k i n := (Nat.le_add_right _ _).trans (Nat.le_succ _)
    refine ⟨n,hn,?_,?_,?_⟩
    · simpa [v] using g n le_rfl le
    · simpa [v] using g _ le le_rfl
    intro t l r
    simpa [v,l.ne',r.ne] using g t l.le r.le
  let W : Set ℕ := {n | ∃ i, markers x n (k i n)}
  have wi : W.Infinite := by
    intro f
    obtain ⟨N,h⟩ := f.bddAbove
    obtain ⟨n,l,m⟩ := freq ∅ (N+1)
    exact (Nat.not_succ_le_self _) (l.trans (h (show n ∈ W from ⟨∅,m⟩)))
  let u := Nat.nth W.Mem
  have ur : range u = W := Nat.range_nth_of_infinite (p := (· ∈ W)) wi
  have us : StrictMono u := Nat.nth_strictMono (p := (· ∈ W)) wi
  have mem (i) : ∃ a, markers x (u i) (k a (u i)) :=
    show u i ∈ W from ur ▸ mem_range_self i
  choose a h using mem
  let b (i) : Set ℕ := s (a i) (u i)
  have m (i) : b i ∈ F := mf _ _
  have seq : BlockSeq b := by
    refine ⟨fun i => (hp.1 _ (m i)).1,fun i => (hp.1 _ (m i)).2,?_⟩
    intro i j l y my z mz
    have le : k (a i) (u i) ≤ u j := by
      by_contra! bad
      have f := (h j).1.symm.trans ((h i).2.2 _ (us l) bad)
      cases f
    exact lt_trans ((stop_high (e := e) (n := u i) (s := s (a i) (u i)) my).trans_le le)
      (high _ _ _ mz)
  refine ⟨b,seq,range_subset_iff.mpr m,
    forall_mem_range.mpr (fun i => ⟨seq.fin i,seq.live i⟩),?_⟩
  intro c hc'
  obtain ⟨i,t⟩ := finiteParents_cofinal (A := A) (b := c) hc'
  obtain ⟨N,bound⟩ := (show (c \ finiteParents i).Finite from t).bddAbove
  obtain ⟨n,l,z⟩ := freq i N
  obtain ⟨j,rfl⟩ : n ∈ range u := ur.symm ▸ (show n ∈ W from ⟨i,z⟩)
  have eq : s (a j) (u j) = s i (u j) := stop_unique inj (h j) z
  refine ⟨b j,mem_range_self j,disjoint_left.mpr ?_⟩
  intro y my cy
  change y ∈ s (a j) (u j) at my
  rw [eq] at my
  exact (high i _ _ my).not_ge ((bound ⟨cy,disjoint_left.mp (avoidF i _) my⟩).trans l)

/-- Lemma 61. -/
theorem BlockSS.ss (h : BlockSS A) (ha : A.Infinite) (hc : #A < covering category) :
    SS A := by
  intro F hp
  obtain ⟨b,hb,sub,p⟩ := thin_positive_blocks ha hc (F := F) hp
  obtain ⟨c,m,z⟩ := h b hb p
  refine ⟨c,m,(z.image hb.injective.injOn).mono ?_⟩
  rintro _ ⟨i,q,rfl⟩
  exact ⟨sub (mem_range_self _),q⟩

theorem blockSS_agree (ha : A.Infinite) (hc : #A < covering category) :
    (BlockSS A ↔ SS A) ∧ (OmegaBlockSS A ↔ SS A) :=
  ⟨⟨fun h => h.ss ha hc,fun h => (omegaBlockSS_of_ss h).block⟩,
    ⟨fun h => h.block.ss ha hc,omegaBlockSS_of_ss⟩⟩

end InfinitaryCombinatorics.MADTheory
