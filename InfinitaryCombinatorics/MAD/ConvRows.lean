import InfinitaryCombinatorics.MAD.Conv

/-!
# Rational rows accumulating at a new point

For a prescribed set of fewer than continuum many reals choose an interior
point x and infinitely many other points yₙ converging to x, all outside
the prescribed set. Small rational rows tending to yₙ yield a conv-positive
set meeting each old set with only those accumulation points finitely.
This replaces a partition into perfect sets in BGHR, Lemma 42.
-/

namespace InfinitaryCombinatorics.MADTheory.Conv
open Set Filter Topology Cardinal

private noncomputable def edge (x : ℝ) (n : ℕ) := x + 1 / ((n : ℝ) + 1)

private theorem edge_gt (x : ℝ) (n : ℕ) : x < edge x n := by
  exact lt_add_of_pos_right x (one_div_pos.mpr (add_pos_of_nonneg_of_pos
    (Nat.cast_nonneg n) zero_lt_one))

private theorem edge_tendsto (x : ℝ) : Tendsto (edge x) atTop (𝓝 x) := by
  simpa only [edge,add_zero] using!
    (tendsto_const_nhds (x := x)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- An infinite rational row above a prescribed centre, inside the chosen interval. -/
theorem row {x y : ℝ} (hx : 0 < x) (hy : x < y) (h1 : y ≤ 1) :
    ∃ u : ℕ → Point, (range u).Infinite ∧ Tendsto (val ∘ u) atTop (𝓝 x) ∧
      ∀ m, x < val (u m) ∧ val (u m) < y := by
  have aux (m : ℕ) : ∃ p : Point, x < val p ∧ val p < y ∧ val p < edge x m := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hy (edge_gt x m))
    obtain ⟨h,k⟩ := lt_min_iff.mp hq'
    exact ⟨⟨q,(hx.trans hq).le,h.le.trans h1⟩,hq,h,k⟩
  choose u hu using aux
  have ht : Tendsto (val ∘ u) atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (edge_tendsto x)
      (fun m => (hu m).1.le) (fun m => (hu m).2.2.le)
  refine ⟨u,?_,ht,fun m => ⟨(hu m).1,(hu m).2.1⟩⟩
  intro hf
  have hx' := (hf.image val).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun m => mem_image_of_mem val (mem_range_self m))
  obtain ⟨_,⟨m,rfl⟩,he⟩ := hx'
  exact (hu m).1.ne he.symm

/-- The old set need not be in the ideal; only its behaviour at our new
points matters. In particular, no uniform rate for the old sets is used. -/
theorem escape_points {F : Set ℝ} (hc : #F < 𝔠) :
    ∃ D : Set Point, SetIdeal.Positive ideal D ∧
      ∀ s : Set Point, (∀ x ∉ F, SparseAt s x) → (D ∩ s).Finite := by
  classical
  have fresh (a b : ℝ) (hab : a < b) : ∃ x ∈ Ioo a b, x ∉ F := by
    by_contra! h
    exact hc.not_ge ((mk_Ioo_real hab).symm.trans_le (mk_le_mk_of_subset h))
  obtain ⟨x,⟨hx,h1⟩,hxf⟩ := fresh 0 1 zero_lt_one
  let b (n) := min 1 (edge x n)
  choose y hy hf using fun n => fresh x (b n) (lt_min h1 (edge_gt x n))
  have ht : Tendsto y atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (edge_tendsto x)
      (fun n => (hy n).1.le) (fun n => (hy n).2.le.trans (min_le_right _ _))
  have hiy : (range y).Infinite := by
    intro hfy
    obtain ⟨n,he⟩ := hfy.isClosed.mem_of_tendsto ht (Eventually.of_forall
      (fun i => mem_range_self i))
    exact (hy n).1.ne he.symm
  choose u hi hu hq using fun n =>
    row (hx.trans (hy n).1) (hy n).2 (min_le_left _ _)
  let D := ⋃ n, range (u n)
  refine ⟨D,?_,?_⟩
  · intro hd
    obtain ⟨S,hs,he⟩ := sparse_of_small hd
    obtain ⟨n,hn⟩ : ∃ n, y n ∉ S := by
      by_contra! hn
      exact hiy (hs.subset (range_subset_iff.mpr hn))
    exact hi n (((he _ hn).finite_row (hu n)).subset
      fun _ h => ⟨mem_iUnion_of_mem n h,h⟩)
  · intro s hs
    obtain ⟨U,hU,hu'⟩ := hs x hxf
    obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (edge_tendsto x)).2 _ hr)
    have hfirst := (finite_Iio N).biUnion fun i _ =>
      (hs (y i) (hf i)).finite_row (hu i)
    refine (hfirst.union hu').subset ?_
    rintro _ ⟨hp,ha⟩
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hp
    obtain ⟨m,rfl⟩ := hi'
    rcases lt_or_ge i N with h|h
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,h,ha,mem_range_self m⟩)
    · exact Or.inr ⟨ha,hsub ⟨hl.trans ((hy i).1.trans (hq i m).1),
        ((hq i m).2.trans_le (min_le_right _ _)).trans (hN i h)⟩⟩

end InfinitaryCombinatorics.MADTheory.Conv
