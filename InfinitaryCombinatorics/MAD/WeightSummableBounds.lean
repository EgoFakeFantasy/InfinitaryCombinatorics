import InfinitaryCombinatorics.MAD.WeightSummableTest
import InfinitaryCombinatorics.MAD.WeightLimits
import InfinitaryCombinatorics.Filters.SummableCoding

/-!
# Summable bounds for weighted width

Give a point mass equal to the reciprocal of its block allowance or
the reciprocal of its block length. The first ideal lies below weighted
width. The second contains weighted width if the sum of the relative
allowances is finite.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology
open scoped ENNReal NNReal

/-- Tails of a summable majorant control all the indicated intersections,
uniformly in the set. -/
theorem weight_tail_of_majorant (w : ℕ → ℝ≥0) (C : ℕ → Set ℕ) {b : ℕ → ℝ≥0∞}
    (total : (∑' n, b n) ≠ ∞) {ε : ℝ≥0∞} (pos : 0 < ε) :
    ∃ N : ℕ, ∀ s : Set ℕ, (∀ n, weight w (s ∩ C n) ≤ b n) →
      weight w (s ∩ ⋃ n, C (n + N)) ≤ ε := by
  obtain ⟨N,small⟩ := ((tendsto_order.mp
    (ENNReal.tendsto_sum_nat_add b total)).2 _ pos).exists
  refine ⟨N,fun s bound => ?_⟩
  rw [inter_iUnion]
  exact ((weight_submeasure w).countable_union (weight_lsc w) _).trans
    ((tsum_le_tsum fun n => bound (n + N)).trans small.le)

namespace weightedWidth
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ}

/-- The rate is zero off the blocks. -/
noncomputable def rowRate (C : ℕ → Set ℕ) (h : ℕ → ℕ) (x : ℕ) : ℝ≥0 := by
  classical
  exact if hit : ∃ n, x ∈ C n then (h hit.choose : ℝ≥0)⁻¹ else 0

theorem rowRate_eq (sep : Pairwise fun i j => Disjoint (C i) (C j))
    (h : ℕ → ℕ) {n x : ℕ} (mem : x ∈ C n) :
    rowRate C h x = (h n : ℝ≥0)⁻¹ := by
  classical
  have hit : ∃ i, x ∈ C i := ⟨n,mem⟩
  have same : hit.choose = n := by_contra fun ne =>
    disjoint_left.mp (sep ne) hit.choose_spec mem
  unfold rowRate
  rw [dite_eq_left hit,same]

theorem rowRate_mass (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (pos : ∀ n, 0 < h n)
    {n : ℕ} {s : Set ℕ} (sub : s ⊆ C n) :
    weight (rowRate C h) s = (s.ncard : ℝ≥0∞) / h n := by
  have fin := (hc n).subset sub
  have eq := weight_of_constant (I := fin.toFinset) (w := rowRate C h)
    (r := (h n : ℝ≥0)⁻¹) (fun _ m => rowRate_eq sep h (sub (fin.mem_toFinset.mp m)))
  rw [fin.coe_toFinset,← ncard_eq_toFinset_card s fin,ENNReal.coe_inv
    (Nat.cast_ne_zero.mpr (pos n).ne'),ENNReal.coe_natCast] at eq
  exact eq

theorem rowRate_tall (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (cover : (⋃ n, C n) = univ)
    (lim : Tendsto h atTop atTop) : Tall (summableIdeal (rowRate C h)) := by
  refine (summable_tall_iff _).mpr fun ε he => ?_
  obtain ⟨N,cap⟩ := eventually_atTop.1
    ((tendsto_order.mp (ENNReal.tendsto_inv_nat_nhds_zero.comp lim)).2 _ he)
  obtain ⟨m,early⟩ := ((finite_Iio N).biUnion fun n _ => hc n).bddAbove
  refine ⟨m+1,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, C n by rw [cover]; trivial)
  have late : N ≤ n := le_of_not_gt fun lt =>
    (show m < x from hx).not_ge (early (mem_iUnion₂.mpr ⟨n,lt,hn⟩))
  rw [rowRate_eq sep h hn]
  exact ENNReal.coe_inv_le.trans (by rw [ENNReal.coe_natCast]; exact (cap n late).le)

theorem summable_le (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (pos : ∀ n, 0 < h n) :
    PcfProject.Ideal.Le (summableIdeal (rowRate C h)) (weightedWidth C h) := by
  intro p hp
  obtain ⟨k,bound⟩ := ENNReal.exists_nat_gt (show weight (rowRate C h) {x | p x} ≠ ∞ from hp)
  apply (small_iff hc {x | p x}).mpr
  refine ⟨k,fun n => ?_⟩
  have le := ((weight_submeasure (rowRate C h)).mono
    (show {x | p x} ∩ C n ⊆ {x | p x} from inter_subset_left)).trans bound.le
  rw [rowRate_mass hc sep pos inter_subset_right,
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr (pos n).ne') (ENNReal.natCast_ne_top _),
    ← Nat.cast_mul] at le
  exact Nat.cast_le.mp le

/-- Reciprocal block lengths. -/
noncomputable def lengthRate (C : ℕ → Set ℕ) := rowRate C (fun n => (C n).ncard)

theorem lengthRate_proper (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (len : ∀ n, 0 < (C n).ncard) :
    (summableIdeal (lengthRate C)).IsProper := by
  intro bad
  have fin : (summableIdeal (lengthRate C)).Small (· ∈ ⋃ n, C n) :=
    (summableIdeal (lengthRate C)).subset_small bad (fun _ _ => trivial)
  change weight (lengthRate C) (⋃ n, C n) ≠ ∞ at fin
  have mass (n : ℕ) : weight (lengthRate C) (C n) = 1 := by
    rw [lengthRate,rowRate_mass hc sep len (n := n) Subset.rfl,
      ENNReal.div_self (Nat.cast_ne_zero.mpr (len n).ne') (ENNReal.natCast_ne_top _)]
  rw [weight_iUnion_disjoint _ _ sep] at fin
  apply fin
  simp only [mass]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Multiplying every allowance by a fixed constant preserves this sum bound. -/
theorem sum_scaled (C : ℕ → Set ℕ)
    (total : (∑' n, (h n : ℝ≥0∞) / (C n).ncard) ≠ ∞) (k : ℕ) :
    (∑' n, ((k * h n : ℕ) : ℝ≥0∞) / (C n).ncard) ≠ ∞ := by
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_assoc,ENNReal.tsum_mul_left] at total ⊢
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) total

theorem le_summable (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) (cover : (⋃ n, C n) = univ)
    (len : ∀ n, 0 < (C n).ncard) (total : (∑' n, (h n : ℝ≥0∞) / (C n).ncard) ≠ ∞) :
    PcfProject.Ideal.Le (weightedWidth C h) (summableIdeal (lengthRate C)) := by
  intro p hp
  let s := {x | p x}
  obtain ⟨k,cap⟩ := (small_iff hc s).mp hp
  have eq : s = ⋃ n, s ∩ C n := by rw [← inter_iUnion,cover,inter_univ]
  change weight (lengthRate C) s ≠ ∞
  rw [eq]
  apply ne_top_of_le_ne_top (sum_scaled C total k)
  refine ((weight_submeasure (lengthRate C)).countable_union (weight_lsc _)
    (fun n => s ∩ C n)).trans (tsum_le_tsum ?_)
  intro n
  dsimp only
  rw [lengthRate,rowRate_mass hc sep len (n := n) inter_subset_right]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (cap n)) _

end weightedWidth
end InfinitaryCombinatorics.SetIdeal
