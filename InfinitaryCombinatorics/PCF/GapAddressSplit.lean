import InfinitaryCombinatorics.PCF.GapCutTests

/-!
# Stationary omitted cuts see the unshifted low law and both high laws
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
/-- A cut in the second branch is an actual omission, not just a
large value or a reflection point of a threshold test. -/
def SplitAtGap (k b : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (C Q T S : Set (Point δ)) (g : Point δ → Point δ)
    (V : Point δ → Ideal (Point δ)) (i : Point δ) : Prop :=
  i ∈ T ∧ b i ∉ range (horizontalRow k 0) ∧ ℵ₀ < Order.cof (Iio i) ∧
    ∃ D : Set (Iio i), GapTrace k G C S i D ∧ ReflectsAt (S ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (S ∩ cutSlice C i D) i U → GapTerminalReadings k b G Q S g i V U

theorem GapAddresses.split_stationary
    (p : GapAddresses k b T (highCountableSites k b A) g)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hq : Q ⊆ E) (ht : T ⊆ C) (hA : IsClub A)
    (hs : A ⊆ StrictLimitPoints T)
    (he : ∀ j ∈ A, Order.cof (Iio j) = ℵ₀ → b j ∈ range (horizontalRow k 0)) :
    PcfProject.Stationary {i | SplitAtGap k b G C Q T (highCountableSites k b A) g V i} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd h.uncountable
  apply stationary_mono _ (stationary_inter_isClub hcf q.missed
    (strictLimitPoints_isClub hcf hA.isCofinal))
  rintro i ⟨⟨hi,hm⟩,ha⟩
  have hco := (aleph0_le_cof_initial ha).lt_of_ne' fun hc => hm
    (he i (strictLimitPoints_subset_of_dirSupClosed hA.dirSupClosed ha) hc)
  obtain ⟨D,f⟩ := q.gap_trace h hA hs hco hi ha hm
  exact ⟨hi,hm,hco,D,f,f.reflects (p.sub.trans ht),
    fun _ hU => p.readings q h hq hi hm f.toFrozenTrace hU⟩

end InfinitaryCombinatorics.PCF
