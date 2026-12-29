import InfinitaryCombinatorics.MAD.WeightLevels
import InfinitaryCombinatorics.MAD.DenseSmall

/-!
# Density between two widths on one partition

Where the second allowance stays within a fixed multiple of the first,
the full block lengths must also be bounded relative to the first.
Conversely this condition lets a single layer for the second allowance
retain unbounded relative width for the first.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set Filter Cardinal Invariants MADTheory

variable {C : ℕ → Set ℕ} {h g : ℕ → ℕ}

/-- No covering or positivity assumption on the two allowances is needed. -/
theorem denseSmall_iff (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) :
    DenseSmall (weightedWidth C h) (weightedWidth C g) ↔
      ∀ k : ℕ, ∃ r : ℕ, ∀ n, g n ≤ k * h n → (C n).ncard ≤ r * h n := by
  constructor
  · intro dense k
    let X := ⋃ i ∈ {i | g i ≤ k * h i}, C i
    have sm : (weightedWidth C h).Small (· ∈ X) := by
      by_contra live
      obtain ⟨Y,sub,pos,small⟩ := dense X live
      obtain ⟨r,bound⟩ := (small_iff hc Y).mp small
      refine pos ((small_iff hc Y).mpr ⟨r * k,fun n => ?_⟩)
      rcases (Y ∩ C n).eq_empty_or_nonempty with empty | ⟨x,hx,hn⟩
      · simp [empty]
      obtain ⟨i,le,mem⟩ := mem_iUnion₂.mp (sub hx)
      have eq : i = n := by_contra fun ne => disjoint_left.mp (dis ne) mem hn
      subst i
      rw [mul_assoc]
      exact (bound n).trans (Nat.mul_le_mul_left _ le)
    obtain ⟨r,bound⟩ := (small_iff hc X).mp sm
    refine ⟨r,fun n le => ?_⟩
    have sub : C n ⊆ X ∩ C n := fun _ hx => ⟨mem_iUnion₂.mpr ⟨n,le,hx⟩,hx⟩
    exact (ncard_le_ncard sub ((hc n).subset inter_subset_right)).trans (bound n)
  intro bounded X live
  let D (n) := X ∩ C n
  have fin (n) : (D n).Finite := (hc n).subset inter_subset_right
  have sep : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ ne => (dis ne).mono inter_subset_right inter_subset_right
  obtain ⟨S,small,cap⟩ := layer fin sep g 1
  have sm : (weightedWidth C g).Small (· ∈ (S ∩ X : Set ℕ)) := by
    unfold D at small
    rw [← localize C g X] at small
    exact small
  refine ⟨S ∩ X,inter_subset_right,(positive_iff hc _).mpr ?_,sm⟩
  intro k
  obtain ⟨r,bound⟩ := bounded k
  obtain ⟨n,big⟩ := (positive_iff hc X).mp live (max k r)
  have high : k * h n < g n := by
    by_contra! le
    exact big.not_ge ((ncard_le_ncard inter_subset_right (hc n)).trans
      ((bound n le).trans (Nat.mul_le_mul_right _ (le_max_right _ _))))
  refine ⟨n,?_⟩
  rw [inter_assoc]
  change k * h n < (S ∩ D n).ncard
  rw [cap,one_mul]
  exact lt_min high ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt big)

/-- Any multiplier tending to infinity gives density, with no rate of growth
or monotonicity requirement. -/
theorem denseSmall_mul (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j)))
    (pos : ∀ n, 0 < h n) (b : ℕ → ℕ) (lim : Tendsto b atTop atTop) :
    DenseSmall (weightedWidth C h) (weightedWidth C (fun n => b n * h n)) := by
  refine (denseSmall_iff hc dis).mpr fun k => ?_
  obtain ⟨N,late⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop k))
  obtain ⟨r,cap⟩ := ((finite_Iio N).image fun n => (C n).ncard).bddAbove
  refine ⟨r,fun n le => ?_⟩
  have early : n < N := lt_of_not_ge fun ge =>
    (Nat.mul_lt_mul_of_pos_right (late n ge) (pos n)).not_ge le
  exact (cap (mem_image_of_mem _ (show n ∈ Iio N from early))).trans
    (Nat.le_mul_of_pos_right _ (pos n))

private theorem dense_of_family {J L : SetIdeal ℕ} {A : Set (Set ℕ)}
    (hm : MaximalMod J A) (sm : SmallFamily L A) : DenseSmall J L := by
  intro X live
  obtain ⟨a,mem,pos⟩ := hm.2 X live
  exact ⟨X ∩ a,inter_subset_left,pos,L.subset_small (sm a mem) fun _ hx => hx.2⟩

/-- The same condition exactly characterizes maximal extensions by
generators that are all small for the second width. -/
theorem exists_maximalMod_iff (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) :
    (∃ A, MaximalMod (weightedWidth C h) A ∧ #A = 𝔠 ∧ SmallFamily (weightedWidth C g) A) ↔
      ∀ k : ℕ, ∃ r : ℕ, ∀ n, g n ≤ k * h n → (C n).ncard ≤ r * h n := by
  rw [← denseSmall_iff hc dis]
  exact ⟨fun ⟨_,hm,_,sm⟩ => dense_of_family hm sm,
    fun dense => dense.exists_maximalMod (admissible pos ok) (fsigma C h)⟩

/-- Under 𝔭 = 𝔠 the generators can also refine every positive target
inside the same width restriction. -/
theorem exists_completelySeparableMod_iff (hc : ∀ n, (C n).Finite)
    (dis : Pairwise (fun i j => Disjoint (C i) (C j))) (pos : ∀ n, 0 < h n)
    (ok : (weightedWidth C h).IsProper) (pc : pseudoIntersectionNumber = 𝔠) :
    (∃ A, CompletelySeparableMod (weightedWidth C h) A ∧ #A = 𝔠 ∧
      SmallFamily (weightedWidth C g) A) ↔
      ∀ k : ℕ, ∃ r : ℕ, ∀ n, g n ≤ k * h n → (C n).ncard ≤ r * h n := by
  rw [← denseSmall_iff hc dis]
  refine ⟨fun ⟨_,cs,_,sm⟩ => dense_of_family cs.2.1 sm,fun dense => ?_⟩
  have hj := admissible pos ok
  obtain ⟨A,cs,sm⟩ := dense.exists_completelySeparableMod hj (fsigma C h) pc
  exact ⟨A,cs,cs.card hj,sm⟩

end InfinitaryCombinatorics.SetIdeal.weightedWidth
