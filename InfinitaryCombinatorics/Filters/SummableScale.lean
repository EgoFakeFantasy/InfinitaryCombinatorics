import InfinitaryCombinatorics.Filters.Summable

/-!
# A scale of intervals for summable ideals

On interval n the current rate pays more than the entire preceding length
plus one. The next rate pays at most the n-th term of a convergent series.
Both estimates use the very same partition of ℕ.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter
open scoped ENNReal NNReal

structure SummableScale where
  cut : ℕ → ℕ
  rate : ℕ → ℝ≥0
  budget : ℕ → ℝ≥0
  start : cut 0 = 0
  increasing : StrictMono cut
  positive : ∀ n, 0 < rate n
  decreasing : Antitone rate
  large : ∀ n, (cut n : ℝ≥0) + 1 < ((cut (n+1) - cut n : ℕ) : ℝ≥0) * rate n
  small : ∀ n, ((cut (n+1) - cut n : ℕ) : ℝ≥0) * rate (n+1) ≤ budget n
  finite : (∑' n, (budget n : ℝ≥0∞)) ≠ ∞

namespace SummableScale

private structure Stage where
  p : ℕ
  r : ℝ≥0
  pos : 0 < r

private theorem advance (b : ℝ≥0) (hb : 0 < b) (x : Stage) :
    ∃ y : Stage, x.p < y.p ∧ y.r ≤ x.r ∧
      (x.p : ℝ≥0) + 1 < ((y.p - x.p : ℕ) : ℝ≥0) * x.r ∧
      ((y.p - x.p : ℕ) : ℝ≥0) * y.r ≤ b := by
  obtain ⟨L,hL⟩ := exists_nat_gt (((x.p : ℝ≥0) + 1) / x.r)
  have hpos : 0 < (L : ℝ≥0) := lt_of_le_of_lt zero_le hL
  have hnat : 0 < L := Nat.cast_pos.mp hpos
  let r' := min x.r (b / L)
  have hr : 0 < r' := lt_min x.pos (div_pos hb hpos)
  refine ⟨⟨x.p + L,r',hr⟩, Nat.lt_add_of_pos_right hnat, min_le_left _ _, ?_, ?_⟩
  · change (x.p : ℝ≥0) + 1 < ((x.p + L - x.p : ℕ) : ℝ≥0) * x.r
    rw [Nat.add_sub_cancel_left]
    exact (div_lt_iff₀ x.pos).mp hL
  · change ((x.p + L - x.p : ℕ) : ℝ≥0) * r' ≤ b
    rw [Nat.add_sub_cancel_left]
    exact (le_div_iff₀' hpos).mp (min_le_right _ _)

/-- The sequence of positive budgets can be chosen before any of the cuts. -/
theorem nonempty : Nonempty SummableScale := by
  obtain ⟨b,hb,hfin⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose step hstep using fun n x => advance (b n) (hb n) x
  let t : ℕ → Stage := Nat.rec (motive := fun _ => Stage) ⟨0,1,zero_lt_one⟩ step
  exact ⟨{
    cut := fun n => (t n).p
    rate := fun n => (t n).r
    budget := b
    start := rfl
    increasing := strictMono_nat_of_lt_succ fun n => (hstep n (t n)).1
    positive := fun n => (t n).pos
    decreasing := antitone_nat_of_succ_le fun n => (hstep n (t n)).2.1
    large := fun n => (hstep n (t n)).2.2.1
    small := fun n => (hstep n (t n)).2.2.2
    finite := (hfin.trans ENNReal.one_lt_top).ne }⟩

variable (S : SummableScale)

def block (n : ℕ) : Finset ℕ := Finset.Ico (S.cut n) (S.cut (n+1))

theorem card_block (n : ℕ) : (S.block n).card = S.cut (n+1) - S.cut n :=
  Nat.card_Ico _ _

private theorem exists_above (k : ℕ) : ∃ n : ℕ, k < S.cut (n+1) :=
  ⟨k, (Nat.lt_succ_self k).trans_le (S.increasing.id_le _)⟩

/-- Index of the unique half-open interval containing k. -/
noncomputable def index (k : ℕ) : ℕ := Nat.find (S.exists_above k)

theorem index_upper (k : ℕ) : k < S.cut (S.index k + 1) :=
  Nat.find_spec (S.exists_above k)

theorem index_lower (k : ℕ) : S.cut (S.index k) ≤ k := by
  cases e : S.index k with
  | zero => rw [S.start]; exact Nat.zero_le _
  | succ n =>
    exact Nat.le_of_not_gt (Nat.find_min (S.exists_above k)
      (show n < S.index k by rw [e]; exact Nat.lt_succ_self _))

theorem le_index {n k : ℕ} (h : S.cut n ≤ k) : n ≤ S.index k := by
  by_contra! he
  exact (S.index_upper k).not_ge
    ((S.increasing.monotone (Nat.succ_le_of_lt he)).trans h)

theorem index_mono : Monotone S.index :=
  fun i _ e => S.le_index ((S.index_lower i).trans e)

theorem index_of_mem {n k : ℕ} (h : k ∈ S.block n) : S.index k = n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp h
  exact le_antisymm (Nat.find_min' (S.exists_above k) hu) (S.le_index hl)

theorem rate_le_budget (n : ℕ) : S.rate (n+1) ≤ S.budget n := by
  have h : (1 : ℝ≥0) ≤ ((S.cut (n+1) - S.cut n : ℕ) : ℝ≥0) := by
    exact_mod_cast (show 1 ≤ S.cut (n+1) - S.cut n from
      Nat.sub_pos_of_lt (S.increasing (Nat.lt_succ_self _)))
  exact le_trans (le_mul_of_one_le_left zero_le h) (S.small n)

theorem exists_small_rate {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ n, (S.rate n : ℝ≥0∞) < ε := by
  obtain ⟨n,hn⟩ := ((tendsto_order.mp
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top S.finite)).2 _ he).exists
  exact ⟨n+1,(ENNReal.coe_le_coe.mpr (S.rate_le_budget n)).trans_lt hn⟩

end SummableScale
end InfinitaryCombinatorics.SetIdeal
