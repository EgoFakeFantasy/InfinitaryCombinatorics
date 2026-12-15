import InfinitaryCombinatorics.MAD.Galvin
import InfinitaryCombinatorics.MAD.SSHurewicz
import InfinitaryCombinatorics.Filters.Points

/-!
# Finitely many heavy rows and their transversals

The finite choices used by Brendle–Guzmán–Hrušák–Raghavan, §6, Proposition 80.
No partition hypothesis is needed for the blocker. A transversal is the whole
set of increasing choices through a prescribed finite initial segment of rows.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set

def FiniteRowTrace (Y : ℕ → Set ℕ) (a : Set ℕ) : Prop :=
  {i | (a ∩ Y i).Infinite}.Finite

theorem finiteRowTrace_iff (Y : ℕ → Set ℕ) {a : Set ℕ} :
    FiniteRowTrace Y a ↔ ∃ k, ∀ i ≥ k, (a ∩ Y i).Finite := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (show {i | (a ∩ Y i).Infinite}.Finite from h).bddAbove
    refine ⟨k+1, fun i hi => ?_⟩
    by_contra inf
    exact (Nat.not_succ_le_self k) (hi.trans (hk (show (a ∩ Y i).Infinite from inf)))
  rintro ⟨k,hk⟩
  exact (finite_lt_nat k).subset fun i m => lt_of_not_ge fun h => m (hk i h)

def Transversals (Y : ℕ → Set ℕ) (n : ℕ) : Set (Set ℕ) :=
  {s | ∃ f : ℕ → ℕ, StrictMonoOn f (Iic n) ∧ (∀ i ≤ n, f i ∈ Y i) ∧ s = f '' Iic n}

theorem transversal_finite {Y : ℕ → Set ℕ} {n : ℕ} {s : Set ℕ}
    (hs : s ∈ Transversals Y n) : s.Finite ∧ s.Nonempty := by
  obtain ⟨f,_,_,rfl⟩ := hs
  exact ⟨(finite_Iic n).image f,⟨f n,n,mem_Iic.mpr le_rfl,rfl⟩⟩

theorem transversals_positive {J : SetIdeal ℕ} {Y : ℕ → Set ℕ}
    (ha : J.Admissible) (hy : ∀ i, J.Positive (Y i)) (n : ℕ) :
    J.FinPositive (Transversals Y n) := by
  refine ⟨fun _ hs => transversal_finite hs,fun b hb => ?_⟩
  choose g hg lt using fun (i k : ℕ) => (((hy i).minus hb).infinite ha).exists_gt k
  let f (i : ℕ) : ℕ := Nat.rec (g 0 0) (fun j t => g (j+1) t) i
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => lt (i+1) (f i)
  have ok : ∀ i, f i ∈ Y i \ b
    | 0 => hg 0 0
    | i+1 => hg (i+1) (f i)
  refine ⟨_,⟨f,mono.strictMonoOn _,fun i _ => (ok i).1,rfl⟩,disjoint_left.mpr ?_⟩
  rintro _ ⟨i,_,rfl⟩ hi
  exact (ok i).2 hi

theorem sparse_rows {Y B : ℕ → Set ℕ} (hb : ∀ n, FiniteRowTrace Y (B n)) :
    ∃ r : ℕ → ℕ, r 0 = 0 ∧ StrictMono r ∧ ∀ k, ∀ i < k, (B i ∩ Y (r k)).Finite := by
  choose t ht using fun i => (finiteRowTrace_iff Y).mp (hb i)
  let r (k : ℕ) : ℕ :=
    Nat.rec 0 (fun n a => max (a+1) ((Finset.range (n+1)).sup t)) k
  refine ⟨r,rfl,strictMono_nat_of_lt_succ (fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (r n)) (le_max_left _ ((Finset.range (n+1)).sup t))),?_⟩
  rintro (_ | k) i hi
  · exact absurd hi (Nat.not_lt_zero _)
  exact ht i _ ((Finset.le_sup (f := t) (Finset.mem_range.mpr hi)).trans (le_max_right _ _))

end InfinitaryCombinatorics.MADTheory


/-!
# Blocking all finite selections at once

The deterministic part of BGHR, arXiv:2206.14936, Proposition 80.
One row suffices per interval: if the selected entry at the current
index is below the left endpoint, the preceding selected entry is
below the preceding right endpoint. The induction walks backwards.
A single sparse-row argument handles a countable list of obstacles.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set
variable {Y : ℕ → Set ℕ} {H : ℕ → Set (Set ℕ)}

/-- Keep one selected row between consecutive cut points. -/
def slices (Y : ℕ → Set ℕ) (r u : ℕ → ℕ) : Set ℕ :=
  ⋃ k, Y (r k) ∩ Ico (u k) (u (k+1))

theorem slices_hit {r u : ℕ → ℕ} (hr : StrictMono r) (hz : r 0 = 0) (uz : u 0 = 0)
    (endpt : ∀ k, ∀ n < r (k+1), ∀ s ∈ H n, ∀ a ∈ s, a < u (k+1))
    (sel : ∀ n, H n ⊆ Transversals Y n) :
    ∀ n, ∀ s ∈ H n, (s ∩ slices Y r u).Nonempty := by
  intro n s hs
  obtain ⟨f,hf,hy,eq⟩ := sel n hs
  have hit (k : ℕ) (le : r k ≤ n) (lo : u k ≤ f (r k)) (hi : f (r k) < u (k+1)) :
      (s ∩ slices Y r u).Nonempty :=
    ⟨_,eq.symm ▸ mem_image_of_mem f (show r k ∈ Iic n from le),
      mem_iUnion.mpr ⟨k,hy _ le,lo,hi⟩⟩
  have back (k : ℕ) (le : r k ≤ n) (hi : f (r k) < u (k+1)) :
      (s ∩ slices Y r u).Nonempty := by
    induction k with
    | zero => exact hit 0 le (by rw [uz]; exact Nat.zero_le _) hi
    | succ k ih =>
      by_cases lo : u (k+1) ≤ f (r (k+1))
      · exact hit _ le lo hi
      have lt := hr (Nat.lt_succ_self k)
      have le' := lt.le.trans le
      exact ih le' ((hf le' le lt).trans (lt_of_not_ge lo))
  have ex : ∃ k, r k ≤ n ∧ n < r (k+1) := by
    by_contra bad
    have all (i : ℕ) : r i ≤ n := by
      induction i with
      | zero => rw [hz]; exact Nat.zero_le _
      | succ i ih => exact le_of_not_gt fun lt => bad ⟨i,ih,lt⟩
    exact Nat.not_succ_le_self _ ((hr.id_le (n+1)).trans (all (n+1)))
  obtain ⟨k,le,gt⟩ := ex
  apply back _ le
  exact endpt k n gt s hs _ (eq.symm ▸ mem_image_of_mem f (show r k ∈ Iic n from le))

theorem slices_sparse {r u : ℕ → ℕ} {B : ℕ → Set ℕ}
    (clear : ∀ k, ∀ i < k, ∀ a ∈ B i ∩ Y (r k), a < u k) :
    ∀ i, (slices Y r u ∩ B i).Finite := by
  intro i
  apply ((finite_le_nat i).biUnion fun k _ => finite_lt_nat (u (k+1))).subset
  rintro a ⟨m,b⟩
  obtain ⟨k,hy,lo,hi⟩ := mem_iUnion.mp m
  exact mem_iUnion₂.mpr ⟨k,le_of_not_gt (fun lt => lo.not_gt (clear k i lt a ⟨b,hy⟩)),hi⟩

/-- The blocker is allowed to be finite: in that case it is already in
any admissible ideal and no new AD member is necessary. -/
theorem transversal_blocker {E : Set (Set ℕ)} (ce : E.Countable)
    (he : ∀ a ∈ E, FiniteRowTrace Y a)
    (sel : ∀ n, (H n).Finite ∧ H n ⊆ Transversals Y n) :
    ∃ a, (∀ b ∈ E, (a ∩ b).Finite) ∧ ∀ n, ∀ s ∈ H n, (s ∩ a).Nonempty := by
  obtain ⟨B,eq⟩ := (ce.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hb (n) : FiniteRowTrace Y (B n) := by
    have mem : B n ∈ insert ∅ E := eq.symm ▸ mem_range_self n
    rcases mem_insert_iff.mp mem with e | m
    · exact (finiteRowTrace_iff _).mpr ⟨0,fun _ _ => by simp [e]⟩
    exact he _ m
  obtain ⟨r,hz,hr,hf⟩ := sparse_rows hb
  have bound (k : ℕ) : ∃ t : ℕ,
      (∀ n < r (k+1), ∀ s ∈ H n, ∀ a ∈ s, a < t) ∧
      ∀ i < k+1, ∀ a ∈ B i ∩ Y (r (k+1)), a < t := by
    have fin (n : ℕ) : (⋃₀ H n).Finite :=
      (sel n).1.sUnion (fun _ hs => (transversal_finite ((sel n).2 hs)).1)
    have f₁ := (finite_lt_nat (r (k+1))).biUnion fun n _ => fin n
    have f₂ := (finite_lt_nat (k+1)).biUnion fun i hi => hf _ i hi
    obtain ⟨t,ht⟩ := (f₁.union f₂).bddAbove
    refine ⟨t+1,fun n hn s hs a ha => Nat.lt_succ_of_le (ht (Or.inl ?_)),
      fun i hi a ha => Nat.lt_succ_of_le (ht (Or.inr ?_))⟩
    · exact mem_iUnion₂.mpr ⟨n,hn,s,hs,ha⟩
    exact mem_iUnion₂.mpr ⟨i,hi,ha⟩
  choose t up clean using bound
  let u (n : ℕ) : ℕ := Nat.casesOn n 0 t
  refine ⟨slices Y r u,?_,slices_hit hr hz rfl up (fun n => (sel n).2)⟩
  have all : ∀ n, (slices Y r u ∩ B n).Finite := by
    apply slices_sparse
    rintro (_ | k) i hi
    · exact absurd hi (Nat.not_lt_zero _)
    exact clean k i hi
  intro b mem
  obtain ⟨n,rfl⟩ := show b ∈ range B from eq ▸ mem_insert_of_mem _ mem
  exact all n

end InfinitaryCombinatorics.MADTheory
