import InfinitaryCombinatorics.Forcing.Master
import Mathlib.SetTheory.Cardinal.Continuum

/-! Classical Mathias forcing, with unrestricted infinite reservoirs.
The extension clauses follow the repository's MadMathias presentation.
Here two conditions with equal stems can be incompatible. -/
namespace InfinitaryCombinatorics.Forcing.Mathias
open Set Cardinal

structure Poset where
  stem : Finset ℕ
  pool : Set ℕ
  inf : pool.Infinite
  later : ∀ i ∈ stem, ∀ j ∈ pool, i < j

instance : PartialOrder Poset where
  le p q := q.stem ⊆ p.stem ∧ p.pool ⊆ q.pool ∧ ∀ i ∈ p.stem, i ∉ q.stem → i ∈ q.pool
  le_refl p := ⟨Finset.Subset.refl _,Subset.rfl,fun _ hi hn => (hn hi).elim⟩
  le_trans p q r h k := by
    refine ⟨k.1.trans h.1,h.2.1.trans k.2.1,fun i hi hn => ?_⟩
    by_cases m : i ∈ q.stem
    · exact k.2.2 i m hn
    exact k.2.1 (h.2.2 i hi m)
  le_antisymm p q h k := by
    have es := Finset.Subset.antisymm h.1 k.1
    have ep := Set.Subset.antisymm h.2.1 k.2.1
    cases p
    cases q
    dsimp at es ep
    cases es
    cases ep
    rfl

instance : Nonempty Poset := ⟨⟨∅,univ,infinite_univ,by simp⟩⟩

theorem size : #Poset ≤ 𝔠 := by
  have inj : Function.Injective (fun p : Poset => (p.stem,p.pool)) := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ eq
    simpa using eq
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_set,mk_nat,two_power_aleph0,
    aleph0_mul_continuum]

theorem above (p : Poset) (n : ℕ) : ∃ m ∈ p.pool, n < m := by
  obtain ⟨m,h⟩ := p.inf.exists_notMem_finset (Finset.range (n+1))
  exact ⟨m,h.1,Nat.lt_of_succ_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr h.2))⟩

def addPoint (p : Poset) (m : ℕ) (hm : m ∈ p.pool) : Poset where
  stem := insert m p.stem
  pool := p.pool \ Iic m
  inf := p.inf.diff (finite_Iic m)
  later := by
    intro i hi j hj
    have lt : m < j := lt_of_not_ge hj.2
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact lt
    exact (p.later i h _ hm).trans lt

theorem addPoint_le {p : Poset} {m : ℕ} (hm : m ∈ p.pool) : addPoint p m hm ≤ p :=
  ⟨Finset.subset_insert _ _,fun _ h => h.1,fun _ hi hn =>
    (Finset.mem_insert.mp hi).elim (fun e => e.symm ▸ hm) (fun h => (hn h).elim)⟩

/-- Every selected point after k is in the reservoir chosen after task k. -/
theorem diagonal (p : Poset) (B : ℕ → Poset) (start : B 0 = p)
    (dec : Antitone fun n => (B n).pool) :
    ∃ q ≤ p, q.stem = p.stem ∧
      ∀ k ∈ q.pool, ∀ j ∈ q.pool, k < j → j ∈ (B (k+1)).pool := by
  choose next h using fun k => above (B (k+1)) k
  obtain ⟨x,hx⟩ := p.inf.nonempty
  let a (n : ℕ) : ℕ := Nat.rec x (fun _ => next) n
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun n => (h (a n)).2
  have sub : range a ⊆ p.pool := by
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => exact hx
    | succ n =>
      rw [← start]
      exact dec (Nat.zero_le _) (h (a n)).1
  let q : Poset := ⟨p.stem,range a,infinite_range_of_injective inc.injective,
    fun i hi j hj => p.later i hi j (sub hj)⟩
  refine ⟨q,⟨Finset.Subset.refl _,sub,fun _ hi hn => (hn hi).elim⟩,rfl,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ lt
  have ij := inc.lt_iff_lt.mp lt
  cases j with
  | zero => exact (Nat.not_lt_zero _ ij).elim
  | succ j => exact dec (Nat.succ_le_succ (inc.monotone (Nat.le_of_lt_succ ij))) (h (a j)).1

end InfinitaryCombinatorics.Forcing.Mathias
