import InfinitaryCombinatorics.MAD.CommonReaping
import InfinitaryCombinatorics.MAD.BlockSplitting

/-!
# Simultaneous monochromatic intervals

Each growth function prescribes the right endpoint from the left.
For this stronger requirement the exact bound is min(𝔡,𝔯). The
dominating obstruction concerns entire intervals and does not in
itself obstruct positive color classes for a family of ideals.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Invariants.Cichon
variable {I : Type}

def RichIntervals (g : I → ℕ → ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ (i : I) (n N : ℕ), ∃ m : ℕ, N < m ∧ ∀ k, m ≤ k → k ≤ g i m → c k = n

theorem rich_intervals_of_lt (g : I → ℕ → ℕ)
    (d : #I < dominatingNumber) (r : #I < reapingNumber) :
    ∃ c, RichIntervals g c := by
  let h (i : I) (n : ℕ) := stop (g i) 0 (2*n+1)
  obtain ⟨f,unb⟩ := small_not_dominating ((mk_range_le (f := h)).trans_lt d)
  let p := stop f 0
  let Y (i : I) := {k | g i (p k) < p (k+1)}
  have inf (i) : (Y i).Infinite :=
    wide_blocks (f := f) (g := g i) (unb _ (mem_range_self i))
  obtain ⟨a,many⟩ := colors_below_reaping r Y inf
  have inc : StrictMono p := stop_lt f 0
  have ex (k : ℕ) : ∃ j, k < p (j+1) := ⟨k,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let q (k : ℕ) := Nat.find (ex k)
  have bound (k : ℕ) : k < p (q k + 1) := Nat.find_spec (ex k)
  refine ⟨a ∘ q,fun i n N => ?_⟩
  obtain ⟨j,⟨wide,hj⟩,large⟩ := (many i n).exists_gt N
  refine ⟨p j,large.trans_le (inc.id_le j),fun k lo hi => ?_⟩
  have upper : k < p (j+1) := hi.trans_lt wide
  have eq : q k = j := le_antisymm (Nat.find_min' (ex k) upper) (le_of_not_gt fun lt =>
    ((bound k).trans_le (inc.monotone (Nat.succ_le_of_lt lt))).not_ge lo)
  exact (congrArg a eq).trans (show a j = n from hj)

/-- A dominating family prevents even two colors from occupying
arbitrarily late intervals for every member of that family. -/
theorem no_rich_intervals_of_dominating {D : Set (ℕ → ℕ)} (dom : Dominating D) :
    ¬ ∃ c, RichIntervals (fun i : D => i.val) c := by
  rintro ⟨c,rich⟩
  obtain ⟨b,hb,above⟩ := dom id
  have zeros (N : ℕ) : ∃ m > N, c m = 0 := by
    obtain ⟨K,hK⟩ := above
    obtain ⟨m,late,mono⟩ := rich ⟨b,hb⟩ 0 (max K N)
    exact ⟨m,(le_max_right _ _).trans_lt late,mono m le_rfl
      (hK _ ((le_max_left _ _).trans late.le))⟩
  choose z late zero using zeros
  obtain ⟨f,hf,M,hM⟩ := dom z
  obtain ⟨m,hm,one⟩ := rich ⟨f,hf⟩ 1 M
  exact Nat.zero_ne_one ((zero m).symm.trans (one _ (late m).le (hM _ hm.le)))

theorem no_rich_intervals_of_unreaped {A : Set (Set ℕ)} (bad : Unreaped A) :
    ∃ g : A → ℕ → ℕ, ¬ ∃ c, RichIntervals g c := by
  choose g mem late using fun (a : A) n => (bad.1 a.val a.property).exists_gt n
  refine ⟨g,?_⟩
  rintro ⟨c,rich⟩
  obtain ⟨a,ha,miss⟩ := bad.2 (c ⁻¹' {0})
  let i : A := ⟨a,ha⟩
  apply miss
  constructor
  · intro fin
    obtain ⟨N,hN⟩ := fin.bddAbove
    obtain ⟨m,hm,zero⟩ := rich i 0 N
    exact (hm.trans (late i m)).not_ge (hN ⟨mem i m,zero _ (late i m).le le_rfl⟩)
  intro fin
  obtain ⟨N,hN⟩ := fin.bddAbove
  obtain ⟨m,hm,one⟩ := rich i 1 N
  exact (hm.trans (late i m)).not_ge (hN ⟨mem i m,
    fun h => Nat.one_ne_zero ((one _ (late i m).le le_rfl).symm.trans h)⟩)

/-- Both obstructions occur at their stated sizes. -/
theorem rich_interval_threshold :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (g : I → ℕ → ℕ), #I = κ ∧
      ¬ ∃ c, RichIntervals g c} (min dominatingNumber reapingNumber) := by
  constructor
  · rcases le_total dominatingNumber reapingNumber with le | le
    · obtain ⟨D,dom,card⟩ := exists_minimum_dominating
      rw [min_eq_left le]
      exact ⟨D,fun i => i.val,card,no_rich_intervals_of_dominating dom⟩
    obtain ⟨A,bad,card⟩ := exists_minimum_unreaped
    obtain ⟨g,fail⟩ := no_rich_intervals_of_unreaped bad
    rw [min_eq_right le]
    exact ⟨A,g,card,fail⟩
  rintro κ ⟨I,g,rfl,fail⟩
  exact le_of_not_gt fun lt => fail
    (rich_intervals_of_lt g (lt_min_iff.mp lt).1 (lt_min_iff.mp lt).2)

end InfinitaryCombinatorics.MADTheory
