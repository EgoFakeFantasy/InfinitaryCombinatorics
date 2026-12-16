import InfinitaryCombinatorics.PCF.RawCutAccumulation

/-!
# An escaping family of raw inputs simultaneously visible below a split cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
/-- The receiver club still has all the unshifted and shifted laws.
The stripe need only be cofinal, never claimed measure one. -/
theorem SplitAtGap.raw_family (hx : SplitAtGap k b G C Q T S g V i)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (a : GapAddresses k b T S g) (hs : T ⊆ C) (hY : (V i).Eventually Y) :
    ∃ (D : Set (Iio i)) (X : Set (Point δ)) (d : ℕ),
      GapTrace k G C S i D ∧ X ⊆ Q ∩ Iio i ∧ X ⊆ Y ∧ RawCutStripe k G i X d ∧
      Disjoint X (cutSlice C i D) ∧ (∀ j ∈ D, j.val ∈ StrictLimitPoints X) ∧
      ReflectsAt (S ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (S ∩ cutSlice C i D) i U → GapTerminalReadings k b G Q S g i V U := by
  obtain ⟨ht,hm,hi,L,f,_,hw⟩ := hx
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hh : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i ht hm)
  have hv := q.table.active i (q.active ht)
  obtain ⟨X,hX,hy,d,p⟩ := h.raw_stripe hi hv.cut hv.value hh hY
  let D := L ∩ {j : Iio i | j.val ∈ StrictLimitPoints X}
  have hd : cutSlice C i D ⊆ cutSlice C i L := by
    rintro j ⟨hc,hj,hL,_⟩
    exact ⟨hc,hj,hL⟩
  have f' : GapTrace k G C S i D :=
    ⟨⟨hi,f.club.inter hi.ne' (p.local_acc hi),fun _ hj => f.read _ (hd hj)⟩,
      fun _ hj => f.saturated _ hj.1⟩
  exact ⟨D,X,d,f',hX,hy,p,p.disjoint f'.toFrozenTrace,fun _ h' => h'.2,
    f'.reflects (a.sub.trans hs),fun _ hU => hw _ (hU.enlarge
      (inter_subset_inter Subset.rfl hd))⟩

end InfinitaryCombinatorics.PCF
