import InfinitaryCombinatorics.MAD.DyadicSelection

/-!
# One dyadic response for countably many successive sequences

BGHR, Lemma 64, in the local combinatorial form. A failure of arbitrarily
light choices yields one density-zero orthogonal blocker together with
one old small set. Otherwise all tests are packed into one new member.
-/

namespace InfinitaryCombinatorics.MADTheory.Dyadic
open Set SetIdeal BlockDensity

variable {A : Set (Set ℕ)} {X : ℕ → ℕ → Set ℕ}

def Ready (A : Set (Set ℕ)) (X : ℕ → ℕ → Set ℕ) :=
  ∀ i m, ∀ C, InIdeal A C → ∃ j, Disjoint (X i j) C ∧
    ∀ n, m * (keep (cell n) (X i j)).card < 2^n

theorem blocker (hs : SmallFamily densityZero A) (hc : A.Countable)
    (seq : ∀ i, BlockSeq (X i)) (e : ¬ Ready A X) :
    ∃ i C B, InIdeal A C ∧ densityZero.Small (· ∈ B) ∧ B ∈ Orthogonal A ∧
      ∀ j, ¬ Disjoint (X i j) (C ∪ B) := by
  unfold Ready at e
  push Not at e
  obtain ⟨i,m,C,small,h⟩ := e
  obtain ⟨B,hb,o,meet⟩ := transversal hs hc (seq i) m
  refine ⟨i,C,B,small,hb,o,fun j dis => ?_⟩
  obtain ⟨x,hx,p⟩ := meet j (h j (dis.mono_right subset_union_left))
  exact Set.disjoint_left.mp dis hx (Or.inr p)

/-- Every chosen block gets its own interval of dyadic rows. -/
theorem pack (hc : A.Countable) (seq : ∀ i, BlockSeq (X i)) (rdy : Ready A X) :
    ∃ B, densityZero.Small (· ∈ B) ∧ B ∈ Orthogonal A ∧ ∀ i, {j | X i j ⊆ B}.Infinite := by
  classical
  obtain ⟨B,mono,sm,cof⟩ := countable_parents hc
  obtain ⟨e,onto⟩ := exists_surjective_nat (ℕ × ℕ)
  let u d := (e d).1
  have many (i) : {d | u d = i}.Infinite := by
    intro fin
    apply (infinite_univ (α := ℕ))
    refine (fin.image (fun d => (e d).2)).subset fun y _ => ?_
    obtain ⟨d,hd⟩ := onto (i,y)
    exact ⟨d,congrArg Prod.fst hd,congrArg Prod.snd hd⟩
  have get (d l : ℕ) : ∃ j N : ℕ, l < N ∧ Disjoint (X (u d) j) (B d) ∧
      (∀ x ∈ X (u d) j, 2^l ≤ x ∧ x < 2^N) ∧
      ∀ n, d * (keep (cell n) (X (u d) j)).card < 2^n := by
    obtain ⟨j,dis,light⟩ := rdy (u d) d _ ((sm d).union
      (inIdeal_of_finite A (finite_lt_nat (2^l))))
    obtain ⟨M,b⟩ := ((seq (u d)).fin j).bddAbove
    let N := max l M + 1
    refine ⟨j,N,Nat.lt_succ_of_le (le_max_left _ _),
      dis.mono_right subset_union_left,fun x m => ⟨?_,?_⟩,light⟩
    · exact le_of_not_gt fun t => Set.disjoint_left.mp dis m (Or.inr t)
    · exact (b m).trans_lt ((Nat.lt_succ_of_le (le_max_right l M)).trans_le (grow.id_le N))
  choose j N later avoid scope light using get
  let cut (n : ℕ) : ℕ := Nat.rec 0 (fun d l => N d l) n
  let y d := X (u d) (j d (cut d))
  have inc : StrictMono cut := strictMono_nat_of_lt_succ fun n => later n (cut n)
  have fin (d) : (y d).Finite := (seq (u d)).fin _
  have span (n d x : ℕ) (m : x ∈ cell n) (p : x ∈ y d) :
      cut d ≤ n ∧ n < cut (d+1) :=
    ⟨Nat.le_of_lt_succ (grow.lt_iff_lt.mp
      ((scope d (cut d) x p).1.trans_lt (Finset.mem_Ico.mp m).2)),
      grow.lt_iff_lt.mp ((Finset.mem_Ico.mp m).1.trans_lt (scope d (cut d) x p).2)⟩
  let z := ⋃ d, y d
  have one (n d) (l : cut d ≤ n) (v : n < cut (d+1)) :
      keep (cell n) z ⊆ keep (cell n) (y d) := by
    intro x hm
    obtain ⟨m,t⟩ := mem_keep.mp hm
    obtain ⟨i,q⟩ := mem_iUnion.mp t
    obtain ⟨a,b⟩ := span n i x m q
    rcases lt_trichotomy i d with h | h | h
    · exact (b.not_ge ((inc.monotone h).trans l)).elim
    · exact mem_keep.mpr ⟨m,h ▸ q⟩
    exact (v.not_ge ((inc.monotone h).trans a)).elim
  have zero : densityZero.Small (· ∈ z) := by
    apply (cutoff z).mpr
    intro m
    apply (finite_lt_nat (cut m)).subset
    intro n heavy
    change 2^n ≤ m * (keep (cell n) z).card at heavy
    by_contra low
    have hi : cut m ≤ n := le_of_not_gt low
    have fresh : (keep (cell n) z).Nonempty := by
      by_contra e'
      rw [Finset.not_nonempty_iff_eq_empty.mp e',Finset.card_empty,mul_zero] at heavy
      exact (pow_pos (show (0:ℕ) < 2 by decide) n).not_ge heavy
    obtain ⟨x,t⟩ := fresh
    obtain ⟨a,p⟩ := mem_keep.mp t
    obtain ⟨d,q⟩ := mem_iUnion.mp p
    obtain ⟨l,v⟩ := span n d x a q
    have le : m ≤ d := Nat.le_of_lt_succ (inc.lt_iff_lt.mp (hi.trans_lt v))
    exact (light d (cut d) n).not_ge
      (heavy.trans (Nat.mul_le_mul le (Finset.card_le_card (one n d l v))))
  have orth : z ∈ Orthogonal A := by
    intro a ma
    obtain ⟨i,t⟩ := cof a (inIdeal_of_mem ma)
    refine ((finite_lt_nat i).biUnion (fun d _ => fin d)).subset ?_
    rintro x ⟨m,p⟩
    obtain ⟨d,l⟩ := mem_iUnion.mp m
    exact mem_iUnion₂.mpr ⟨d,lt_of_not_ge (fun k =>
      Set.disjoint_left.mp (avoid d (cut d)) l (mono k (t p))),l⟩
  refine ⟨z,zero,orth,fun i small => ?_⟩
  obtain ⟨M,b⟩ := (small.biUnion fun j' _ => (seq i).fin j').bddAbove
  obtain ⟨d,eq,hd⟩ := not_subset.mp (show ¬ {d | u d = i} ⊆ Iic M from
    fun h => many i ((finite_le_nat _).subset h))
  change u d = i at eq
  obtain ⟨x,hx⟩ := (seq (u d)).live (j d (cut d))
  have s : X i (j d (cut d)) ⊆ z := by
    rw [← eq]
    exact subset_iUnion y d
  have v : x ≤ M := b (mem_iUnion₂.mpr ⟨_,s,by rwa [← eq]⟩)
  exact hd ((inc.id_le d).trans ((grow.id_le _).trans
    ((scope d (cut d) x hx).1.trans v)))

end InfinitaryCombinatorics.MADTheory.Dyadic
