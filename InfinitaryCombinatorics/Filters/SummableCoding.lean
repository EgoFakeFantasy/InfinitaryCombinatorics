import InfinitaryCombinatorics.Filters.SummableComparison
import InfinitaryCombinatorics.Filters.SummableScale

/-!
# Coding subsets of ℕ by summable ideals

Only odd intervals may be marked. Every even interval retains the larger
rate, so the resulting ideal is proper even for the code of the whole set.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

/-- A constant rate on a finite set gives its cardinality times that rate. -/
theorem weight_of_constant {w : ℕ → ℝ≥0} {I : Finset ℕ} {r : ℝ≥0}
    (h : ∀ i ∈ I, w i = r) :
    weight w (I : Set ℕ) = (I.card : ℝ≥0∞) * r := by
  unfold weight
  rw [tsum_eq_sum (s := I) (by
    intro i hi
    rw [indicator_of_notMem (show i ∉ (I : Set ℕ) from hi)])]
  calc
    _ = ∑ _i ∈ I, (r : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [indicator_of_mem (show i ∈ (I : Set ℕ) from hi), h i hi]
    _ = _ := by simp

namespace SummableScale

def marked (A : Set ℕ) := (fun i => 2*i + 1) '' A

theorem odd_marked {A : Set ℕ} {i : ℕ} : 2*i + 1 ∈ marked A ↔ i ∈ A := by
  constructor
  · rintro ⟨j,hj,e⟩
    change 2*j + 1 = 2*i + 1 at e
    have eq : i = j := by omega
    exact eq.symm ▸ hj
  · exact fun h => ⟨i,h,rfl⟩

theorem even_unmarked (A : Set ℕ) (i : ℕ) : 2*i ∉ marked A := by
  rintro ⟨j,_,e⟩
  change 2*j + 1 = 2*i at e
  omega

variable (S : SummableScale) (A : Set ℕ)

open Classical in
def value (n : ℕ) : ℝ≥0 := if n ∈ marked A then S.rate (n+1) else S.rate n

def code (k : ℕ) : ℝ≥0 := S.value A (S.index k)

theorem value_le (n : ℕ) : S.value A n ≤ S.rate n := by
  unfold value
  split
  · exact S.decreasing (Nat.le_succ _)
  · exact le_rfl

theorem le_value (n : ℕ) : S.rate (n+1) ≤ S.value A n := by
  unfold value
  split
  · exact le_rfl
  · exact S.decreasing (Nat.le_succ _)

theorem value_antitone : Antitone (S.value A) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (S.value_le A j).trans
      ((S.decreasing (Nat.succ_le_of_lt h)).trans (S.le_value A i))

theorem code_positive (k : ℕ) : 0 < S.code A k :=
  (S.positive _).trans_le (S.le_value A _)

theorem code_antitone : Antitone (S.code A) :=
  fun _ _ h => S.value_antitone A (S.index_mono h)

/-- Marking a block controls the rate everywhere to its right as well. -/
theorem code_le_marked {n k : ℕ} (hn : n ∈ marked A) (h : S.cut n ≤ k) :
    S.code A k ≤ S.rate (n+1) := by
  refine le_trans (S.value_antitone A (S.le_index h)) ?_
  simp [value,hn]

private theorem code_small {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ N, ∀ k ≥ N, (S.code A k : ℝ≥0∞) < ε := by
  obtain ⟨n,hn⟩ := S.exists_small_rate he
  refine ⟨S.cut n,fun k hk => ?_⟩
  exact (ENNReal.coe_le_coe.mpr ((S.value_le A (S.index k)).trans
    (S.decreasing (S.le_index hk)))).trans_lt hn

theorem code_tendsto : Tendsto (S.code A) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge zero_le h).elim,fun ε he => ?_⟩
  obtain ⟨n,hn⟩ := S.code_small A (ENNReal.coe_pos.mpr he)
  exact eventually_atTop.mpr ⟨n,fun k hk => ENNReal.coe_lt_coe.mp (hn k hk)⟩

theorem code_tall : Tall (summableIdeal (S.code A)) := by
  apply (summable_tall_iff _).mpr
  intro ε he
  obtain ⟨n,hn⟩ := S.code_small A he
  exact ⟨n,fun k hk => (hn k hk).le⟩

theorem large_block {n : ℕ} (hn : n ∉ marked A) :
    (S.cut n : ℝ≥0∞) + 1 < weight (S.code A) (S.block n : Set ℕ) := by
  have h : ∀ k ∈ S.block n, S.code A k = S.rate n := by
    intro k hk
    simp [code,S.index_of_mem hk,value,hn]
  rw [weight_of_constant h,S.card_block]
  simpa only [ENNReal.coe_add,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_one]
    using ENNReal.coe_lt_coe.mpr (S.large n)

theorem code_proper : (summableIdeal (S.code A)).IsProper := by
  intro hs
  obtain ⟨N,hN⟩ := summable_tail (u := S.code A) (s := univ) hs zero_lt_one
  have sub : (S.block (2*N) : Set ℕ) ⊆ univ \ Iio N := by
    intro k hk
    have h : S.cut (2*N) ≤ k := (Finset.mem_Ico.mp hk).1
    have l : 2*N ≤ k := (S.increasing.id_le _).trans h
    exact ⟨mem_univ _,not_lt.mpr (by omega : N ≤ k)⟩
  exact (S.large_block A (even_unmarked A N)).not_ge
    (((weight_submeasure _).mono sub).trans (hN.trans (le_add_left le_rfl)))

variable {A} {B : Set ℕ}

theorem code_le (h : AlmostSubset A B) :
    PcfProject.Ideal.Le (summableIdeal (S.code A)) (summableIdeal (S.code B)) := by
  obtain ⟨N,hN⟩ := almostSubset_iff_eventually.mp h
  apply summable_le_of_eventually_le
  refine ⟨S.cut (2*N),fun k hk => ?_⟩
  have l := S.le_index hk
  by_cases hm : S.index k ∈ marked A
  · have hm' : S.index k ∈ marked B := by
      obtain ⟨i,hi,e⟩ := hm
      change 2*i + 1 = S.index k at e
      exact ⟨i,hN i (by omega) hi,e⟩
    simp [code,value,hm,hm']
  · exact (S.value_le B (S.index k)).trans (by simp [code,value,hm])

end SummableScale
end
end InfinitaryCombinatorics.SetIdeal
