import InfinitaryCombinatorics.MAD.WeightedWidth
import InfinitaryCombinatorics.Filters.SummableComparison
import InfinitaryCombinatorics.MAD.FiniteSquare
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The summable test for a map out of weighted width

On each finite block maximize the pullback mass of a set of at most
one allowance. The sum of those maxima and the mass over omitted
points give an exact test, even for maps with infinite fibers.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set
open scoped ENNReal NNReal

theorem weight_iUnion_disjoint (w : ℕ → ℝ≥0) (D : ℕ → Set ℕ)
    (sep : Pairwise fun i j => Disjoint (D i) (D j)) :
    weight w (⋃ n, D n) = ∑' n, weight w (D n) := by
  have dis : (univ : Set ℕ).PairwiseDisjoint D := fun _ _ _ _ h => sep h
  unfold weight
  simp_rw [← tsum_subtype]
  exact tsum_iUnion (f := fun i => (w i : ℝ≥0∞)) dis

namespace weightedWidth
variable {C : ℕ → Set ℕ} {h : ℕ → ℕ} {w : ℕ → ℝ≥0} {f : ℕ → ℕ}

/-- A maximizing subset of each block. Ties can be resolved independently. -/
def RowMaximum (C : ℕ → Set ℕ) (h : ℕ → ℕ) (w : ℕ → ℝ≥0) (f : ℕ → ℕ)
    (P : ℕ → Set ℕ) : Prop :=
  ∀ n, P n ⊆ C n ∧ (P n).ncard ≤ h n ∧ ∀ s ⊆ C n, s.ncard ≤ h n →
    weight w (f ⁻¹' s) ≤ weight w (f ⁻¹' P n)

theorem exists_rowMaximum (hc : ∀ n, (C n).Finite) (h : ℕ → ℕ) (w : ℕ → ℝ≥0)
    (f : ℕ → ℕ) : ∃ P, RowMaximum C h w f P := by
  let B (n : ℕ) := {s : Set ℕ | s ⊆ C n ∧ s.ncard ≤ h n}
  have fin (n : ℕ) : (B n).Finite := (hc n).powerset.subset fun _ m => m.1
  have ne (n : ℕ) : (B n).Nonempty := ⟨∅,empty_subset _,by simp⟩
  choose P mem max using fun n => Set.exists_max_image (B n)
    (fun s => weight w (f ⁻¹' s)) (fin n) (ne n)
  exact ⟨P,fun n => ⟨(mem n).1,(mem n).2,fun s sub cap => max n s ⟨sub,cap⟩⟩⟩

variable {P : ℕ → Set ℕ}

/-- A test of width k costs at most k times the one-layer maximum. -/
theorem RowMaximum.bound (top : RowMaximum C h w f P) (hc : ∀ n, (C n).Finite)
    (n k : ℕ) {s : Set ℕ} (sub : s ⊆ C n) (cap : s.ncard ≤ k * h n) :
    weight w (f ⁻¹' s) ≤ (k : ℝ≥0∞) * weight w (f ⁻¹' P n) := by
  induction k generalizing s with
  | zero =>
    have eq := (ncard_eq_zero ((hc n).subset sub)).mp (by simpa using cap)
    simp [eq,(weight_submeasure w).empty]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases le_total s.ncard (h n) with small | many
    · exact ((top n).2.2 s sub small).trans (le_add_left le_rfl)
    obtain ⟨t,inc,_,card⟩ := exists_subset_ncard_eq many
    have rest : (s \ t).ncard ≤ k * h n := by
      rw [Nat.succ_mul] at cap
      have eq := ncard_sdiff_add_ncard_of_subset inc ((hc n).subset sub)
      omega
    have cover : f ⁻¹' s ⊆ f ⁻¹' (s \ t) ∪ f ⁻¹' t := by
      intro x hx
      exact or_iff_not_imp_right.mpr fun out => ⟨hx,out⟩
    exact ((weight_submeasure w).mono cover).trans
      (((weight_submeasure w).union _ _).trans (add_le_add
        (ih (sdiff_subset.trans sub) rest) ((top n).2.2 _ (inc.trans sub) card.le)))

theorem RowMaximum.katetovMap_iff (top : RowMaximum C h w f P)
    (hc : ∀ n, (C n).Finite) (sep : Pairwise fun i j => Disjoint (C i) (C j)) :
    KatetovMap (weightedWidth C h) (summableIdeal w) f ↔
      weight w (f ⁻¹' (⋃ n, C n)ᶜ) ≠ ∞ ∧ (∑' n, weight w (f ⁻¹' P n)) ≠ ∞ := by
  constructor
  · intro map
    have empty (n : ℕ) : (⋃ i, C i)ᶜ ∩ C n = ∅ :=
      eq_empty_of_forall_notMem fun _ m => m.1 (mem_iUnion.mpr ⟨n,m.2⟩)
    refine ⟨map (⋃ i, C i)ᶜ ((small_iff hc _).mpr ⟨0,fun n => by rw [empty n]; simp⟩),?_⟩
    have sm : (weightedWidth C h).Small (· ∈ ⋃ n, P n) := by
      refine (small_iff hc _).mpr ⟨1,fun n => ?_⟩
      rw [one_mul]
      apply le_trans _ (top n).2.1
      refine ncard_le_ncard ?_ ((hc n).subset (top n).1)
      rintro x ⟨hx,m⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have same : i = n := by_contra fun ne => disjoint_left.mp (sep ne) ((top i).1 hi) m
      exact same ▸ hi
    have dis : Pairwise fun i j => Disjoint (f ⁻¹' P i) (f ⁻¹' P j) := by
      intro i j ne
      exact disjoint_left.mpr fun _ x y =>
        disjoint_left.mp (sep ne) ((top i).1 x) ((top j).1 y)
    have small : weight w (f ⁻¹' ⋃ n, P n) ≠ ∞ := map (⋃ n, P n) sm
    rw [preimage_iUnion,weight_iUnion_disjoint _ _ dis] at small
    exact small
  rintro ⟨outside,total⟩ s sm
  obtain ⟨k,cap⟩ := (small_iff hc _).mp sm
  let D (n) := f ⁻¹' (s ∩ C n)
  have finite : weight w (⋃ n, D n) ≠ ∞ := by
    have bound := ((weight_submeasure w).countable_union (weight_lsc w) D).trans
      (tsum_le_tsum (fun n => top.bound hc n k inter_subset_right (cap n)))
    rw [ENNReal.tsum_mul_left] at bound
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) total) bound
  have sub : f ⁻¹' s ⊆ f ⁻¹' (⋃ n, C n)ᶜ ∪ ⋃ n, D n := by
    intro x hx
    by_cases mem : f x ∈ ⋃ n, C n
    · obtain ⟨n,hn⟩ := mem_iUnion.mp mem
      exact Or.inr (mem_iUnion.mpr ⟨n,hx,hn⟩)
    exact Or.inl mem
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨outside,finite⟩)
    (((weight_submeasure w).mono sub).trans ((weight_submeasure w).union _ _))

theorem katetovMap_summable_iff (hc : ∀ n, (C n).Finite)
    (sep : Pairwise fun i j => Disjoint (C i) (C j)) :
    KatetovMap (weightedWidth C h) (summableIdeal w) f ↔
      weight w (f ⁻¹' (⋃ n, C n)ᶜ) ≠ ∞ ∧
      ∃ P, RowMaximum C h w f P ∧ (∑' n, weight w (f ⁻¹' P n)) ≠ ∞ := by
  constructor
  · intro map
    obtain ⟨P,top⟩ := exists_rowMaximum hc h w f
    obtain ⟨out,total⟩ := (top.katetovMap_iff hc sep).mp map
    exact ⟨out,P,top,total⟩
  rintro ⟨out,P,top,total⟩
  exact (top.katetovMap_iff hc sep).mpr ⟨out,total⟩

end weightedWidth
end InfinitaryCombinatorics.SetIdeal
