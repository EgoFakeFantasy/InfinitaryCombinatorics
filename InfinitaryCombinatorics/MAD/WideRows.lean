import InfinitaryCombinatorics.MAD.ModuloConvergence
import InfinitaryCombinatorics.Invariants.Splitting

/-!
# Convergence along wide finite rows

A convergent restriction of a sequence yields a common limit for large
pieces of infinitely many rows whenever the restriction meets the rows
in unbounded relative width. Constant rows recover sequential compactness.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter Topology

variable {X : Type*}

/-- On infinitely many rows, the selected columns converge uniformly to one
point and eventually outnumber every fixed multiple of the row weight. -/
def WideRowLimit [TopologicalSpace X] (h l : ℕ → ℕ) (u : ℕ → ℕ → X) : Prop :=
  ∃ (D : Set ℕ) (H : ℕ → Finset ℕ) (x : X), D.Infinite ∧
    (∀ n ∈ D, ∀ j ∈ H n, j < l n) ∧
    (∀ r : ℕ, ∃ N, ∀ n ∈ D, N ≤ n → r * h n < (H n).card) ∧
    ∀ V ∈ 𝓝 x, ∃ N, ∀ n ∈ D, N ≤ n → ∀ j ∈ H n, u n j ∈ V

/-- Concatenate the prescribed initial segments of the rows. -/
theorem flatten_rows {q : ℕ → ℕ} (mono : StrictMono q) (h0 : q 0 = 0)
    (u : ℕ → ℕ → X) :
    ∃ v : ℕ → X, ∀ n j, j < q (n+1) - q n → v (q n + j) = u n j := by
  have cover (k : ℕ) : ∃ n, k ∈ Ico (q n) (q (n+1)) := by
    have ex : ∃ n : ℕ, k < q (n+1) :=
      ⟨k, (Nat.lt_succ_self k).trans_le (mono.id_le _)⟩
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    cases h : Nat.find ex with
    | zero => rw [h0]; exact Nat.zero_le _
    | succ n =>
      have lt : n < Nat.find ex := by rw [h]; exact Nat.lt_succ_self n
      exact le_of_not_gt (Nat.find_min ex lt)
  choose row mem using cover
  refine ⟨fun k => u (row k) (k - q (row k)), ?_⟩
  intro n j hj
  have up : q n + j < q (n+1) := by omega
  have same : row (q n + j) = n := by
    have hk := mem (q n + j)
    apply le_antisymm
    · exact Nat.le_of_lt_succ (mono.lt_iff_lt.mp (hk.1.trans_lt up))
    · exact Nat.le_of_lt_succ (mono.lt_iff_lt.mp ((Nat.le_add_right _ _).trans_lt hk.2))
  change u (row (q n + j)) (q n + j - q (row (q n + j))) = u n j
  rw [same, Nat.add_sub_cancel_left]

variable [TopologicalSpace X]

theorem wideRowLimit_of_intervals {u : ℕ → ℕ → X} {q h : ℕ → ℕ}
    {Y : Set ℕ} {x : X} {v : ℕ → X} (mono : StrictMono q)
    (hits : ∀ r N : ℕ, ∃ n ≥ N, r * h n < (Y ∩ Ico (q n) (q (n+1))).ncard)
    (eq : ∀ n j, j < q (n+1) - q n → v (q n + j) = u n j)
    (conv : ∀ V ∈ 𝓝 x, AlmostSubset Y (v ⁻¹' V)) :
    WideRowLimit h (fun n => q (n+1) - q n) u := by
  let B (n : ℕ) := Y ∩ Ico (q n) (q (n+1))
  let T (n : ℕ) := (fun j => q n + j) ⁻¹' B n
  have len {n j : ℕ} (hj : j ∈ T n) : j < q (n+1) - q n := by
    have up : q n + j < q (n+1) := hj.2.2
    omega
  have fin (n : ℕ) : (T n).Finite :=
    (finite_Iio (q (n+1) - q n)).subset fun _ hj => len hj
  let H (n : ℕ) := (fin n).toFinset
  have card (n : ℕ) : (H n).card = (B n).ncard := by
    have bij : BijOn (fun j => q n + j) (T n) (B n) := by
      refine ⟨fun _ hj => hj, fun _ _ _ _ h => Nat.add_left_cancel h, ?_⟩
      intro k hk
      have same := Nat.add_sub_of_le (show q n ≤ k from hk.2.1)
      refine ⟨k - q n, ?_, same⟩
      change q n + (k - q n) ∈ B n
      rwa [same]
    exact (ncard_eq_toFinset_card _ (fin n)).symm.trans bij.ncard_eq
  let R (r : ℕ) := {n | r * h n < (B n).ncard}
  have many (r : ℕ) : (R r).Infinite := by
    intro finite
    obtain ⟨b,hb⟩ := finite.bddAbove
    obtain ⟨n,hn,hit⟩ := hits r (b+1)
    exact (Nat.not_succ_le_self b) (hn.trans (hb (show n ∈ R r from hit)))
  let e := Invariants.risingSelector R many
  have inc : StrictMono e := Invariants.risingSelector_strictMono R many
  refine ⟨range e, H, x, infinite_range_of_injective inc.injective,
    fun n _ _ hj => len ((fin n).mem_toFinset.mp hj), ?_, ?_⟩
  · intro r
    refine ⟨e r, ?_⟩
    rintro _ ⟨i,rfl⟩ hi
    rw [card]
    exact (Nat.mul_le_mul_right _ (inc.le_iff_le.mp hi)).trans_lt
      (show i * h (e i) < (B (e i)).ncard from Invariants.risingSelector_mem R many i)
  · intro V hv
    obtain ⟨N,tail⟩ := almostSubset_iff_eventually.mp (conv V hv)
    refine ⟨N, ?_⟩
    intro n _ hn j hj
    have mem : j ∈ T n := (fin n).mem_toFinset.mp hj
    rw [← eq n j (len mem)]
    exact tail _ ((hn.trans (mono.id_le n)).trans (Nat.le_add_right _ _)) mem.1

/-- For constant rows, any nonempty selection recovers the row value. -/
theorem seqCompactSpace_of_wideRows {l : ℕ → ℕ}
    (h : ∀ u : ℕ → ℕ → X, WideRowLimit (fun _ => 1) l u) : SeqCompactSpace X := by
  constructor
  intro v _
  obtain ⟨D,H,x,inf,_,wide,conv⟩ := h (fun n _ => v n)
  obtain ⟨e,mono,mem⟩ := Nat.exists_strictMono_subsequence (P := (· ∈ D)) (by
    intro N
    obtain ⟨n,hn,lt⟩ := inf.exists_gt N
    exact ⟨n,lt,hn⟩)
  refine ⟨x,mem_univ _,e,mono,tendsto_def.mpr ?_⟩
  intro V hv
  obtain ⟨M,big⟩ := wide 0
  obtain ⟨N,tail⟩ := conv V hv
  apply (mono.tendsto_atTop.eventually (eventually_ge_atTop (max M N))).mono
  intro i hi
  have pos : 0 < (H (e i)).card := by
    simpa using big _ (mem i) ((le_max_left M N).trans hi)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp pos
  exact tail _ (mem i) ((le_max_right M N).trans hi) j hj

end InfinitaryCombinatorics.MADTheory
