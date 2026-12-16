import InfinitaryCombinatorics.PCF.FrozenTowerLaw

/-!
# A nonvacuous split at a genuinely omitted uncountable cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
theorem FrozenTrace.on_reflection (p : FrozenTrace k G C i D)
    (ht : ReflectsAt T i) (hs : T ⊆ C) :
    ReflectsAt (T ∩ cutSlice C i D) i := by
  apply stationary_mono _ (stationary_inter_isClub p.uncountable.ne' ht p.club)
  exact fun j hj => ⟨hj.1,hs hj.1,j.property,hj.2⟩

/-- Even though the terminal maximum is omitted, every tail law on
one stationary trace reads the expected unshifted values. The very same
laws, joined to the prescribed table, all read the omitted value. -/
theorem RecurrentPrefixTower.terminal_law_split (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hq : Q ⊆ E) (hs : T ⊆ C)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : ReflectsAt T i)
    (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), FrozenTrace k G C i D ∧ ReflectsAt (T ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (T ∩ cutSlice C i D) i U → TerminalLawPair k b G Q i V U := by
  obtain ⟨D,p⟩ := h.local_club hi
  have hiT := ht.mem_club (one_lt_aleph0.trans hi) q.club Subset.rfl
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hu : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i hiT hm)
  exact ⟨D,p,p.on_reflection ht hs,fun _ hU =>
    p.pair h q hq hu inter_subset_left inter_subset_right hU⟩

end InfinitaryCombinatorics.PCF
