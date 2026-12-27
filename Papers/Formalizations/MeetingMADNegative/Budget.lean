import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The literal weighted packet budget

These lemmas formalize the analytic cost bookkeeping for the fixed
summable-source construction. The source is the actual dependent sum
of finite rows; there is no uniform-size or disjoint-target hypothesis.
-/ 
namespace Formalizations.MeetingMADNegative

open scoped BigOperators ENNReal

/-- The row-by-row retained source weights. -/
noncomputable def rowCost {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑ i : Fin (k n), if f ⟨n,i⟩ ∈ X then v ⟨n,i⟩ else 0

/-- The actual weighted preimage of a target set, not merely a row profile. -/
noncomputable def preimageCost {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞)
    (f : (Σ n, Fin (k n)) → ℕ) (X : Set ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' x, if f x ∈ X then v x else 0

/-- Every row's selected indices. -/
noncomputable def hitIndices {k : ℕ → ℕ}
    (f : (Σ n, Fin (k n)) → ℕ) (X : Set ℕ) (n : ℕ) :
    Finset (Fin (k n)) := by
  classical
  exact Finset.univ.filter (fun i => f ⟨n,i⟩ ∈ X)

@[simp] theorem mem_hitIndices {k : ℕ → ℕ} (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (n : ℕ) (i : Fin (k n)) :
    i ∈ hitIndices f X n ↔ f ⟨n,i⟩ ∈ X := by
  classical
  simp [hitIndices]

theorem preimageCost_eq_tsum_rows {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) : preimageCost v f X = ∑' n, rowCost v f X n := by
  classical
  unfold preimageCost rowCost
  rw [tsum_sigma']
  simp only [tsum_fintype]

theorem rowCost_eq_sum_hits {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (n : ℕ) :
    rowCost v f X n = ∑ i ∈ hitIndices f X n, v ⟨n,i⟩ := by
  classical
  unfold rowCost hitIndices
  rw [Finset.sum_filter]

/-- Cardinal anchors are charged against a literal maximum source weight. -/
theorem rowCost_le_card_mul {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (m : ℕ → ℝ≥0∞) (n : ℕ)
    (hm : ∀ i : Fin (k n), v ⟨n,i⟩ ≤ m n) :
    rowCost v f X n ≤ (hitIndices f X n).card * m n := by
  classical
  rw [rowCost_eq_sum_hits]
  calc
    ∑ i ∈ hitIndices f X n, v ⟨n,i⟩
        ≤ ∑ _i ∈ hitIndices f X n, m n :=
      Finset.sum_le_sum (fun i _ => hm i)
    _ = (hitIndices f X n).card * m n := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- The branchwise summable budget survives adding at most h n anchors at
stage n, when those anchors' total potential weight is summable. -/
theorem anchor_budget_add
    (m : ℕ → ℝ≥0∞) (r h r' : ℕ → ℕ)
    (hr : (∑' n, (r n : ℝ≥0∞) * m n) < ∞)
    (hh : (∑' n, (h n : ℝ≥0∞) * m n) < ∞)
    (h' : ∀ n, r' n ≤ r n + h n) :
    (∑' n, (r' n : ℝ≥0∞) * m n) < ∞ := by
  calc
    (∑' n, (r' n : ℝ≥0∞) * m n)
        ≤ ∑' n, ((r n : ℝ≥0∞) * m n + (h n : ℝ≥0∞) * m n) := by
      apply tsum_le_tsum
      intro n
      have hcast : (r' n : ℝ≥0∞) ≤ (r n : ℝ≥0∞) + (h n : ℝ≥0∞) := by
        exact_mod_cast h' n
      change (r' n : ℝ≥0∞) * m n ≤ (r n : ℝ≥0∞) * m n + (h n : ℝ≥0∞) * m n
      rw [← add_mul]
      gcongr
    _ < ∞ := by rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hr,hh⟩

/-- Finite exceptions to a summable bound are harmless, with explicit
finiteness of every exceptional value. -/
theorem tsum_lt_top_of_eventual_bound
    (a b : ℕ → ℝ≥0∞) (ha : ∀ n, a n < ∞)
    (hb : (∑' n, b n) < ∞) (N : ℕ)
    (h : ∀ n ≥ N, a n ≤ b n) :
    (∑' n, a n) < ∞ := by
  classical
  let c : ℕ → ℝ≥0∞ := fun n => if n < N then a n else 0
  have hc : (∑' n, c n) < ∞ := by
    rw [tsum_eq_sum (s := Finset.range N) (by
      intro n hn
      simp only [Finset.mem_range] at hn
      simp [c,hn])]
    exact ENNReal.sum_lt_top.mpr (fun n hn => by simpa [c, Finset.mem_range.mp hn] using ha n)
  calc
    (∑' n, a n) ≤ ∑' n, (b n + c n) := by
      apply tsum_le_tsum
      intro n
      by_cases hn : n < N
      · simp only [c,hn,ite_true]
        exact le_add_self
      · simp only [c,hn,ite_false, add_zero]
        exact h n (Nat.le_of_not_gt hn)
    _ < ∞ := by rw [tsum_add]; exact ENNReal.add_lt_top.mpr ⟨hb,hc⟩

/-- An eventual row-cardinality bound implies that the actual source
preimage belongs to the fixed summable ideal (finite total weight). -/
theorem finite_preimageCost_of_eventual_hits {k : ℕ → ℕ}
    (v : (Σ n, Fin (k n)) → ℝ≥0∞) (f : (Σ n, Fin (k n)) → ℕ)
    (X : Set ℕ) (m : ℕ → ℝ≥0∞) (r : ℕ → ℕ)
    (hm : ∀ n, m n < ∞) (hv : ∀ n i, v ⟨n,i⟩ ≤ m n)
    (hr : (∑' n, (r n : ℝ≥0∞) * m n) < ∞)
    (N : ℕ) (hX : ∀ n ≥ N, (hitIndices f X n).card ≤ r n) :
    preimageCost v f X < ∞ := by
  rw [preimageCost_eq_tsum_rows]
  refine tsum_lt_top_of_eventual_bound (rowCost v f X)
    (fun n => (r n : ℝ≥0∞) * m n) ?_ hr N ?_
  · intro n
    exact lt_of_le_of_lt (rowCost_le_card_mul v f X m n (hv n))
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top _)) (hm n))
  · intro n hn
    calc
      rowCost v f X n ≤ (hitIndices f X n).card * m n :=
        rowCost_le_card_mul v f X m n (hv n)
      _ ≤ (r n : ℝ≥0∞) * m n := by
        have hc : ((hitIndices f X n).card : ℝ≥0∞) ≤ r n := by exact_mod_cast hX n hn
        gcongr

#print axioms preimageCost_eq_tsum_rows
#print axioms rowCost_le_card_mul
#print axioms anchor_budget_add
#print axioms tsum_lt_top_of_eventual_bound
#print axioms finite_preimageCost_of_eventual_hits

end Formalizations.MeetingMADNegative
