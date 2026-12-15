import InfinitaryCombinatorics.MAD.DyadicDensity

/-!
# A sparse transversal for all heavy blocks

BGHR, Lemma 63. The proof does not require the entire sequence to be
heavy. It hits every heavy block, even if the set of these indices is
finite. Each footprint on row n is bounded by m, independently of n.
-/

namespace InfinitaryCombinatorics.MADTheory.Dyadic
open Set SetIdeal BlockDensity

variable {A : Set (Set ℕ)} {b : ℕ → Set ℕ}

noncomputable section

def touches (b : ℕ → Set ℕ) (m n : ℕ) :=
  {j | 2^n ≤ m * (keep (cell n) (b j)).card}

theorem few (h : BlockSeq b) (m n : ℕ) :
    ∃ U : Finset ℕ, (U : Set ℕ) = touches b m n ∧ U.card ≤ m := by
  classical
  have fin : (touches b m n).Finite := by
    refine (h.touch (cell n).finite_toSet).subset fun i e => ?_
    have v : 0 < m * (keep (cell n) (b i)).card :=
      lt_of_lt_of_le (pow_pos (show (0:ℕ) < 2 by decide) n) e
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (keep (cell n) (b i)).card by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,mul_zero] at v
      exact lt_irrefl _ v)
    exact ⟨x,(mem_keep.mp hx).2,(mem_keep.mp hx).1⟩
  let U := fin.toFinset
  let f (i) := keep (cell n) (b i)
  have dis : (U : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ x y => ne
      (h.unique (mem_keep.mp x).2 (mem_keep.mp y).2)
  have cov : U.biUnion f ⊆ cell n := by
    intro x hx
    obtain ⟨_,_,u⟩ := Finset.mem_biUnion.mp hx
    exact (mem_keep.mp u).1
  have bound : U.card * 2^n ≤ m * 2^n := by
    calc
      _ = ∑ _i ∈ U, (2:ℕ)^n := by simp
      _ ≤ ∑ i ∈ U, m * (f i).card :=
        Finset.sum_le_sum fun _ p => (fin.mem_toFinset.mp p)
      _ = m * (U.biUnion f).card := by rw [Finset.card_biUnion dis,Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card cov).trans_eq (size _))
  exact ⟨U,fin.coe_toFinset,le_of_not_gt fun l =>
    bound.not_gt (Nat.mul_lt_mul_of_pos_right l (pow_pos (by decide) _))⟩

private theorem select (h : BlockSeq b) (E : Set ℕ) (m n : ℕ) :
    ∃ u : Finset ℕ, u ⊆ cell n ∧ u.card ≤ m ∧
      (m * (keep (cell n) E).card < 2^n → Disjoint (u : Set ℕ) E) ∧
      ∀ i ∈ touches b m n, (b i ∩ (u : Set ℕ)).Nonempty := by
  classical
  obtain ⟨U,eq,l⟩ := few h m n
  let light := m * (keep (cell n) E).card < 2^n
  have pick (i : U) : ∃ x ∈ cell n, x ∈ b i ∧ (light → x ∉ E) := by
    have w : 2^n ≤ m * (keep (cell n) (b i)).card :=
      show i.val ∈ touches b m n from eq ▸ (show i.val ∈ (U : Set ℕ) from i.property)
    by_contra! no
    have v : 0 < m * (keep (cell n) (b i)).card :=
      lt_of_lt_of_le (pow_pos (show (0:ℕ) < 2 by decide) n) w
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (keep (cell n) (b i)).card by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad,mul_zero] at v
      exact lt_irrefl _ v)
    have hn := (no x (mem_keep.mp hx).1 (mem_keep.mp hx).2).1
    apply (show m * (keep (cell n) E).card < 2^n from hn).not_ge
    refine w.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro y p
    exact mem_keep.mpr ⟨(mem_keep.mp p).1,(no y (mem_keep.mp p).1 (mem_keep.mp p).2).2⟩
  choose x hx hbx he using pick
  let r := Finset.univ.image x
  refine ⟨r,?_,Finset.card_image_le.trans (by simpa using l),?_,?_⟩
  · intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact hx a
  · intro z
    apply Set.disjoint_left.mpr
    intro i hi
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
    exact he a z
  intro i hi
  rw [← eq] at hi
  let a : U := ⟨i,hi⟩
  exact ⟨x a,hbx a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩

/-- The exceptional rows can be handled without avoiding E. -/
theorem transversal (hs : SmallFamily densityZero A) (hc : A.Countable)
    (h : BlockSeq b) (m : ℕ) :
    ∃ B, densityZero.Small (· ∈ B) ∧ B ∈ Orthogonal A ∧
      ∀ i, (∃ n, i ∈ touches b m n) → (b i ∩ B).Nonempty := by
  obtain ⟨E,he,inc⟩ := envelope hs hc
  choose u sub size' ok hit using select h E m
  have rare (d : ℕ) : {n | 2^n ≤ d * (u n).card}.Finite := by
    refine (finite_le_nat (d*m)).subset fun n w => ?_
    exact (show n ≤ 2^n from grow.id_le n).trans
      (le_trans w (Nat.mul_le_mul_left _ (size' n)))
  have small : {n | ((u n : Set ℕ) ∩ E).Nonempty}.Finite := by
    apply ((cutoff E).mp he m).subset
    rintro n ⟨x,hx,hx'⟩
    exact le_of_not_gt fun l => Set.disjoint_left.mp (ok n l) hx hx'
  have both := patch sub rare inc small
  refine ⟨_,both.1,both.2,?_⟩
  rintro i ⟨n,w⟩
  obtain ⟨x,hx,hx'⟩ := hit n i w
  exact ⟨x,hx,mem_iUnion.mpr ⟨n,hx'⟩⟩

end
end InfinitaryCombinatorics.MADTheory.Dyadic
