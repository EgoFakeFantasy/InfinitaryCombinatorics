import InfinitaryCombinatorics.MAD.WeightDiagonal

/-!
# Counting large fibres in a matched pair of rows

For a reduction out of a maximal extension, fix one supplying row for
each receiving row. Points with a large fibre must form a small set.
The remaining fibres can contribute at most a prescribed fraction of
the relative capacity of their receiving row.
-/

namespace InfinitaryCombinatorics.SetIdeal.weightedWidth
open Set MADTheory

variable {C D : ℕ → Set ℕ} {h g : ℕ → ℕ} {f : ℕ → ℕ} {A : Set (Set ℕ)}

theorem reindex_target (hd : ∀ j, (D j).Finite) {J : SetIdeal ℕ}
    (map : KatetovMap J (weightedWidth D g) f) (p : ℕ → ℕ) :
    KatetovMap J (weightedWidth (fun n => D (p n)) (fun n => g (p n))) f := by
  intro a m
  obtain ⟨k,b⟩ := (small_iff hd _).mp (map a m)
  exact (small_iff (fun n => hd (p n)) _).mpr ⟨k,fun n => b (p n)⟩

private theorem sum_fibres {X B : Set ℕ} (hx : X.Finite) (hb : B.Finite) (f : ℕ → ℕ) :
    (f ⁻¹' X ∩ B).ncard = ∑ y ∈ hx.toFinset, (f ⁻¹' {y} ∩ B).ncard := by
  let F (y : ℕ) := f ⁻¹' {y} ∩ B
  have sep : X.PairwiseDisjoint F := by
    intro y _ z _ ne
    exact disjoint_left.mpr fun x hy hz => ne
      ((show f x = y from hy.1).symm.trans hz.1)
  have eq : f ⁻¹' X ∩ B = ⋃ y ∈ X, F y := by
    apply Subset.antisymm
    · exact fun x m => mem_iUnion₂.mpr ⟨f x,m.1,rfl,m.2⟩
    rintro x hx
    obtain ⟨y,hy,eq,mem⟩ := mem_iUnion₂.mp hx
    exact ⟨show f x ∈ X from (show f x = y from eq).symm ▸ hy,mem⟩
  rw [eq,hx.ncard_biUnion (s := F) (fun _ _ => hb.subset inter_subset_right) sep,
    finsum_mem_eq_finite_toFinset_sum _ hx]

/-- A fixed multiplier bounds the contribution of the large fibres.
The estimate is uniform in the row and its relative capacity bound. -/
theorem matched_fibre_bound (hc : ∀ n, (C n).Finite)
    (disj : Pairwise fun i j => Disjoint (C i) (C j))
    (hd : ∀ j, (D j).Finite) (pos : ∀ n, 0 < h n) (pg : ∀ n, 0 < g n)
    (ha : MaximalMod (weightedWidth C h) A)
    (map : KatetovMap (generatedMod (weightedWidth C h) A) (weightedWidth D g) f)
    (q : ℕ) :
    ∃ k : ℕ, ∀ i m : ℕ, (C i).ncard ≤ m * h i →
      q * (f ⁻¹' C i ∩ D i).ncard ≤ (q*k + m) * g i := by
  let F (i y : ℕ) := (f ⁻¹' {y} ∩ D i).ncard
  let Y := ⋃ i, {y ∈ C i | g i ≤ q * h i * F i y}
  have sm : (weightedWidth C h).Small (· ∈ Y) := by
    by_contra live
    obtain ⟨a,mem,hit⟩ := ha.2 Y live
    obtain ⟨r,bound⟩ := (small_iff hd _).mp (map a (generatedMod_mem _ mem))
    refine hit ((small_iff hc _).mpr ⟨q*r,fun i => ?_⟩)
    let X := Y ∩ a ∩ C i
    have hx : X.Finite := (hc i).subset inter_subset_right
    have big (y) (hy : y ∈ hx.toFinset) : g i ≤ q * h i * F i y := by
      have m := hx.mem_toFinset.mp hy
      obtain ⟨j,hj,le⟩ := mem_iUnion.mp m.1.1
      have eq : j = i := by_contra fun ne => disjoint_left.mp (disj ne) hj m.2
      exact eq ▸ le
    have sub : f ⁻¹' X ∩ D i ⊆ f ⁻¹' a ∩ D i := fun _ m => ⟨m.1.1.2,m.2⟩
    refine Nat.le_of_mul_le_mul_right ?_ (pg i)
    calc
      X.ncard * g i = ∑ _y ∈ hx.toFinset, g i := by
        simp [ncard_eq_toFinset_card X hx]
      _ ≤ ∑ y ∈ hx.toFinset, q * h i * F i y := Finset.sum_le_sum big
      _ = q * h i * (f ⁻¹' X ∩ D i).ncard := by
        rw [sum_fibres hx (hd i),Finset.mul_sum]
      _ ≤ q * h i * (r * g i) := Nat.mul_le_mul_left _
        ((ncard_le_ncard sub ((hd i).subset inter_subset_right)).trans (bound i))
      _ = q * r * h i * g i := by ac_rfl
  obtain ⟨k,cap⟩ := (small_iff hd _).mp (map Y (le_generatedMod _ _ _ sm))
  refine ⟨k,fun i m width => ?_⟩
  let Z := C i \ Y
  have hZ : Z.Finite := (hc i).sdiff
  have light (y) (hy : y ∈ hZ.toFinset) : q * h i * F i y ≤ g i := by
    have mem := hZ.mem_toFinset.mp hy
    exact le_of_not_ge fun le => mem.2 (mem_iUnion.mpr ⟨i,mem.1,le⟩)
  have low : q * (f ⁻¹' Z ∩ D i).ncard ≤ m * g i := by
    refine Nat.le_of_mul_le_mul_right ?_ (pos i)
    calc
      q * (f ⁻¹' Z ∩ D i).ncard * h i = q * h i * (f ⁻¹' Z ∩ D i).ncard := by ac_rfl
      _ = ∑ y ∈ hZ.toFinset, q * h i * F i y := by
        rw [sum_fibres hZ (hd i),Finset.mul_sum]
      _ ≤ ∑ _y ∈ hZ.toFinset, g i := Finset.sum_le_sum light
      _ = Z.ncard * g i := by simp [ncard_eq_toFinset_card Z hZ]
      _ ≤ m * h i * g i := Nat.mul_le_mul_right _
        ((ncard_le_ncard sdiff_subset (hc i)).trans width)
      _ = m * g i * h i := by ac_rfl
  have sub : f ⁻¹' C i ∩ D i ⊆ (f ⁻¹' Y ∩ D i) ∪ (f ⁻¹' Z ∩ D i) :=
    fun x m => (Classical.em (f x ∈ Y)).imp (fun y => ⟨y,m.2⟩) (fun y => ⟨⟨m.1,y⟩,m.2⟩)
  have fin := (hd i).subset (union_subset
    (show f ⁻¹' Y ∩ D i ⊆ D i from inter_subset_right)
    (show f ⁻¹' Z ∩ D i ⊆ D i from inter_subset_right))
  refine (Nat.mul_le_mul_left q ((ncard_le_ncard sub fin).trans (ncard_union_le _ _))).trans ?_
  rw [mul_add,add_mul,mul_assoc q k]
  exact Nat.add_le_add (Nat.mul_le_mul_left q (cap i)) low

end InfinitaryCombinatorics.SetIdeal.weightedWidth
