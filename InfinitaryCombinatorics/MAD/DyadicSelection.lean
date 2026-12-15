import InfinitaryCombinatorics.MAD.DyadicTransversal

/-!
# Simultaneous blockers for finite Canjar selections

BGHR, Lemma 65. All the selected finite subfamilies on low indices touch
only finitely many dyadic rows. In each row take just one more point than
the largest missing complement there. This integer choice handles the
one-point first row without pretending that half a point can be chosen.
-/

namespace InfinitaryCombinatorics.MADTheory.Dyadic
open Set SetIdeal BlockDensity

noncomputable section

variable {A : Set (Set ℕ)} {Y : ℕ → Set (Set ℕ)}

/-- Strict inequality for the fraction *missing* from the full row. -/
def full (k : ℕ) : Set (Set ℕ) :=
  {s | ∃ n, s ⊆ (cell n : Set ℕ) ∧ 2^(k+1) * (keep (cell n) sᶜ).card < 2^n}

theorem nonempty {s : Set ℕ} {k : ℕ} (hs : s ∈ full k) : s.Nonempty := by
  obtain ⟨n,_,lt⟩ := hs
  by_contra e
  have all : keep (cell n) sᶜ = cell n := by
    ext x
    exact ⟨fun h => (mem_keep.mp h).1,fun h => mem_keep.mpr ⟨h,fun t => e ⟨x,t⟩⟩⟩
  rw [all,size] at lt
  exact lt.not_ge (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

theorem positive (hs : SmallFamily densityZero A) (k : ℕ) :
    FinPositive (generatedIdeal A) (full k) := by
  constructor
  · intro s h
    have hne := nonempty h
    obtain ⟨n,u,_⟩ := h
    exact ⟨(cell n).finite_toSet.subset u,hne⟩
  intro a ha
  obtain ⟨N,hN⟩ := ((cutoff a).mp (old hs ha) (2^(k+1))).bddAbove
  let n := N+1
  let s := (cell n : Set ℕ) \ a
  have eq : keep (cell n) sᶜ = keep (cell n) a := by
    ext x
    simp only [mem_keep,mem_compl_iff,s,mem_diff,Finset.mem_coe]
    tauto
  refine ⟨s,⟨n,diff_subset,?_⟩,Set.disjoint_left.mpr fun _ h m => h.2 m⟩
  rw [eq]
  exact lt_of_not_ge fun l => Nat.not_succ_le_self N (hN l)

def demand (Y : ℕ → Set (Set ℕ)) (n r : ℕ) : Prop :=
  r = 0 ∨ ∃ k, ∃ s ∈ Y k, s ⊆ (cell n : Set ℕ) ∧ (keep (cell n) sᶜ).card = r

open Classical in
def gap (Y : ℕ → Set (Set ℕ)) (n : ℕ) :=
  Nat.findGreatest (demand Y n) (2^n)

theorem gap_spec (Y : ℕ → Set (Set ℕ)) (n : ℕ) : demand Y n (gap Y n) := by
  classical
  exact Nat.findGreatest_spec (P := demand Y n) (Nat.zero_le _) (Or.inl rfl)

theorem gap_max {n k} {s : Set ℕ} (m : s ∈ Y k) (u : s ⊆ (cell n : Set ℕ)) :
    (keep (cell n) sᶜ).card ≤ gap Y n := by
  classical
  refine Nat.le_findGreatest (P := demand Y n) ?_ (Or.inr ⟨k,s,m,u,rfl⟩)
  rw [← size n]
  exact Finset.card_le_card fun _ h => (mem_keep.mp h).1

theorem gap_small (h : ∀ k, Y k ⊆ full k) (d n : ℕ)
    (late : ∀ k < d, ∀ s ∈ Y k, ¬ s ⊆ (cell n : Set ℕ)) :
    2^(d+1) * gap Y n < 2^n := by
  rcases gap_spec Y n with z | ⟨k,s,m,u,e⟩
  · rw [z,mul_zero]
    exact pow_pos (by decide) _
  obtain ⟨x,hx⟩ := nonempty (h k m)
  obtain ⟨j,sub,lt⟩ := h k m
  have eq : j = n := BlockSeq.unique grid (sub hx) (u hx)
  subst j
  rw [e] at lt
  have le : d ≤ k := le_of_not_gt (fun l => late k l s m u)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show (2:ℕ)^(d+1) ≤ 2^(k+1) from
    grow.monotone (Nat.succ_le_succ le))) lt

theorem negligible (h : ∀ k, (Y k).Finite ∧ Y k ⊆ full k) (d : ℕ) :
    {n | 2^n ≤ d * (gap Y n + 1)}.Finite := by
  let bad (k : ℕ) := ⋃ s ∈ Y k, {n | s ⊆ (cell n : Set ℕ)}
  have finite (k : ℕ) : (bad k).Finite := by
    refine (h k).1.biUnion fun s hs => Set.Subsingleton.finite ?_
    obtain ⟨x,m⟩ := nonempty ((h k).2 hs)
    intro i hi j hj
    exact BlockSeq.unique grid (hi m) (hj m)
  apply ((finite_le_nat (2*d)).union ((finite_lt_nat d).biUnion fun k _ => finite k)).subset
  intro n hn
  by_contra e
  have ht : 2*d < 2^n := lt_of_lt_of_le
    (lt_of_not_ge fun w => e (Or.inl w)) (grow.id_le n)
  have q := gap_small (Y := Y) (fun k => (h k).2) d n
    (fun k l s hs m => e (Or.inr (mem_iUnion₂.mpr ⟨k,l,mem_iUnion₂.mpr ⟨s,hs,m⟩⟩)))
  have b : 2*d * gap Y n < 2^n := by
    apply lt_of_le_of_lt _ q
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (by rw [mul_comm];exact Nat.mul_le_mul_right _ (grow.id_le d))
  change 2^n ≤ d * (gap Y n + 1) at hn
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_add,mul_one] at hn
  omega

private theorem answer (E : Set ℕ) (h : ∀ k, Y k ⊆ full k) (n : ℕ) :
    ∃ u : Finset ℕ, u ⊆ cell n ∧ u.card = gap Y n + 1 ∧
      (2 * (keep (cell n) E).card < 2^n → Disjoint (u : Set ℕ) E) := by
  classical
  let C := keep (cell n) E
  have narrow : 2 * gap Y n < 2^n := gap_small h 0 n (by simp)
  let T := if 2 * C.card < 2^n then C else ∅
  have sub : T ⊆ cell n := by
    unfold T
    split
    · exact fun _ m => (mem_keep.mp m).1
    exact Finset.empty_subset _
  have lt : 2 * T.card < 2^n := by
    unfold T
    split
    · assumption
    simp
  have add := Finset.card_sdiff_add_card_eq_card sub
  rw [size] at add
  obtain ⟨u,hu,card⟩ := Finset.exists_subset_card_eq
    (show gap Y n + 1 ≤ (cell n \ T).card by omega)
  refine ⟨u,fun _ m => (Finset.mem_sdiff.mp (hu m)).1,card,fun l => ?_⟩
  apply Set.disjoint_left.mpr
  intro x hx he
  obtain ⟨hm,ht⟩ := Finset.mem_sdiff.mp (hu hx)
  have eq : T = C := if_pos l
  exact ht (eq.symm ▸ (show x ∈ C from mem_keep.mpr ⟨hm,he⟩))

theorem block_selections (hs : SmallFamily densityZero A) (hc : A.Countable)
    (h : ∀ k, (Y k).Finite ∧ Y k ⊆ full k) :
    ∃ B, densityZero.Small (· ∈ B) ∧ B ∈ Orthogonal A ∧
      ∀ k, ∀ s ∈ Y k, (s ∩ B).Nonempty := by
  obtain ⟨E,he,inc⟩ := envelope hs hc
  choose u sub count ok using answer E (Y := Y) (fun k => (h k).2)
  have rare (d : ℕ) : {n | 2^n ≤ d * (u n).card}.Finite := by
    apply (negligible h d).subset
    intro n m
    change 2^n ≤ d * (u n).card at m
    rw [count] at m
    exact m
  have small : {n | ((u n : Set ℕ) ∩ E).Nonempty}.Finite := by
    apply ((cutoff E).mp he 2).subset
    rintro n ⟨x,hx,hx'⟩
    exact le_of_not_gt fun l => Set.disjoint_left.mp (ok n l) hx hx'
  have both := patch sub rare inc small
  refine ⟨_,both.1,both.2,?_⟩
  intro k s m
  obtain ⟨n,f,_⟩ := (h k).2 m
  by_contra e
  have le : (u n).card ≤ (keep (cell n) sᶜ).card :=
    Finset.card_le_card fun x hx => mem_keep.mpr ⟨sub n hx,
      fun g => e ⟨x,g,mem_iUnion.mpr ⟨n,hx⟩⟩⟩
  exact Nat.not_succ_le_self _ ((count n).symm.le.trans (le.trans (gap_max m f)))

end
end InfinitaryCombinatorics.MADTheory.Dyadic
