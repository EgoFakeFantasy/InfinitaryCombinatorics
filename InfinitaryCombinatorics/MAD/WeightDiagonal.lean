import InfinitaryCombinatorics.MAD.WeightTest
import InfinitaryCombinatorics.MAD.ModuloSupport

/-!
# Diagonal obstructions for maximal extensions of weighted widths

If the allowance on a receiving row dominates that of a supplying row,
a reduction out of a maximal extension can only send bounded relative
width between these rows, uniformly for a prescribed matching. The
remaining points must pass the size test with that destination removed.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set MADTheory

variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ} {f : ℕ → ℕ}
  {A : Set (Set ℕ)}

/-- Run the size test after excluding a specified set of destinations. -/
theorem outside_rows (hc : ∀ n, (C n).Finite)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    {B R : Set ℕ} (fin : B.Finite) {r t : ℕ}
    (test : ∀ s : Set ℕ, (∀ n, (s ∩ C n).ncard ≤ h n) → (f ⁻¹' s ∩ B).ncard ≤ t)
    (cap : ∀ n, h n ≤ t → C n ⊆ R ∨ (C n).ncard ≤ r * h n) :
    (B \ f ⁻¹' R).ncard ≤ (r+1) * t := by
  let E (n : ℕ) := C n \ R
  have fe (n) : (E n).Finite := (hc n).sdiff
  have sep : Pairwise fun i j => Disjoint (E i) (E j) :=
    fun _ _ ne => (disj ne).mono sdiff_subset sdiff_subset
  have test' (s : Set ℕ) (unit : ∀ n, (s ∩ E n).ncard ≤ h n) :
      (f ⁻¹' s ∩ (B \ f ⁻¹' R)).ncard ≤ t := by
    have sub : f ⁻¹' s ∩ (B \ f ⁻¹' R) ⊆ f ⁻¹' (s \ R) ∩ B :=
      fun _ m => ⟨⟨m.1,m.2.2⟩,m.2.1⟩
    refine (ncard_le_ncard sub (fin.subset inter_subset_right)).trans (test _ fun n => ?_)
    have inc : (s \ R) ∩ C n ⊆ s ∩ E n := fun _ m => ⟨m.1.1,m.2,m.1.2⟩
    exact (ncard_le_ncard inc ((fe n).subset inter_subset_right)).trans (unit n)
  by_contra! big
  obtain ⟨n,_,le,wide⟩ := size_test fe sep (N := 0) (f := f) (h := h)
    (A := B \ f ⁻¹' R) fin.sdiff test'
    (fun _ _ _ _ => Nat.zero_le _) big
  rcases cap n le with sub | small
  · rw [show E n = ∅ from sdiff_eq_empty.mpr sub,ncard_empty] at wide
    exact (Nat.not_lt_zero _) wide
  exact wide.not_ge ((ncard_le_ncard sdiff_subset (hc n)).trans small)

/-- On any set of rows where the allowances are ordered, the points
that are sent back into their own rows have bounded relative width. -/
theorem diagonal_bound (hc : ∀ n, (C n).Finite)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (hd : ∀ j, (D j).Finite) (ha : MaximalMod (weightedWidth C h) A)
    (map : KatetovMap (generatedMod (weightedWidth C h) A) (weightedWidth D g) f) :
    ∃ k : ℕ, ∀ j, g j ≤ h j → (f ⁻¹' C j ∩ D j).ncard ≤ k * g j := by
  let Y := ⋃ j ∈ {j | g j ≤ h j}, (f '' D j ∩ C j)
  have sm : (weightedWidth C h).Small (· ∈ Y) := by
    by_contra live
    obtain ⟨a,ma,hit⟩ := ha.2 Y live
    obtain ⟨r,cap⟩ := (small_iff hd _).mp (map a (generatedMod_mem _ ma))
    refine hit ((small_iff hc _).mpr ⟨r,fun n => ?_⟩)
    rcases (Y ∩ a ∩ C n).eq_empty_or_nonempty with empty | ⟨_,hx⟩
    · simp [empty]
    have info {y} (m : y ∈ Y ∩ a ∩ C n) :
        g n ≤ h n ∧ y ∈ f '' (f ⁻¹' a ∩ D n) := by
      obtain ⟨i,le,⟨z,hz,rfl⟩,hi⟩ := mem_iUnion₂.mp m.1.1
      have eq : i = n := by_contra fun ne => disjoint_left.mp (disj ne) hi m.2
      subst i
      exact ⟨le,z,⟨m.1.2,hz⟩,rfl⟩
    have sub : Y ∩ a ∩ C n ⊆ f '' (f ⁻¹' a ∩ D n) := fun _ m => (info m).2
    have fin : (f ⁻¹' a ∩ D n).Finite := (hd n).subset inter_subset_right
    exact (ncard_le_ncard sub (fin.image f)).trans
      ((ncard_image_le fin).trans ((cap n).trans (Nat.mul_le_mul_left r (info hx).1)))
  obtain ⟨k,bound⟩ := (small_iff hd _).mp (map Y (le_generatedMod _ _ _ sm))
  refine ⟨k,fun j le => ?_⟩
  have sub : f ⁻¹' C j ∩ D j ⊆ f ⁻¹' Y ∩ D j :=
    fun _ m => ⟨mem_iUnion₂.mpr ⟨j,le,mem_image_of_mem f m.2,m.1⟩,m.2⟩
  exact (ncard_le_ncard sub ((hd j).subset inter_subset_right)).trans (bound j)

/-- A row which must use its own destination at every proposed loss
precludes a reduction from any maximal extension. -/
theorem not_katetov_generated_of_diagonal (hc : ∀ n, (C n).Finite)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (pos : ∀ n, 0 < h n) (hd : ∀ j, (D j).Finite)
    (ha : MaximalMod (weightedWidth C h) A)
    (gap : ∀ k : ℕ, ∃ j r : ℕ, g j ≤ h j ∧
      (r+1) * (k * g j) < (D j).ncard ∧
      ∀ i, i ≠ j → h i ≤ k * g j → (C i).ncard ≤ r * h i) :
    ¬ Katetov (generatedMod (weightedWidth C h) A) (weightedWidth D g) := by
  rintro ⟨f,map⟩
  have base : KatetovMap (weightedWidth C h) (weightedWidth D g) f :=
    fun a sm => map a (le_generatedMod _ _ _ sm)
  obtain ⟨u,diag⟩ := diagonal_bound (g := g) (f := f) hc disj hd ha map
  obtain ⟨v,_,test⟩ := uniform_pullback hc (locallyFinite_of_disjoint disj) pos hd base
  obtain ⟨j,r,le,big,cap⟩ := gap (u+v)
  have off : (D j \ f ⁻¹' C j).ncard ≤ (r+1) * (v * g j) := by
    refine outside_rows (h := h) (f := f) hc disj (hd j)
      (fun s hs => test s hs j) fun i low => ?_
    rcases eq_or_ne i j with rfl | ne
    · exact Or.inl Subset.rfl
    exact Or.inr (cap i ne (low.trans (Nat.mul_le_mul_right _ (Nat.le_add_left v u))))
  have sub : D j ⊆ (f ⁻¹' C j ∩ D j) ∪ (D j \ f ⁻¹' C j) :=
    fun x m => (Classical.em (f x ∈ C j)).imp (fun y => ⟨y,m⟩) (fun y => ⟨m,y⟩)
  apply big.not_ge
  refine (ncard_le_ncard sub (((hd j).subset inter_subset_right).union (hd j).sdiff)).trans
    ((ncard_union_le _ _).trans ?_)
  rw [add_mul u v,mul_add]
  exact Nat.add_le_add ((diag j le).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))) off

end InfinitaryCombinatorics.SetIdeal.weightedWidth
