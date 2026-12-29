import InfinitaryCombinatorics.MAD.BlockRows
import InfinitaryCombinatorics.MAD.ActiveGenerators

/-!
# Positive restrictions with growing rows

Delete the rows of bounded width at each successive threshold. Disjointness
keeps the loss small. A positive pseudointersection for the generated ideal
then meets only finitely many rows below each threshold.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockRows
open Set SetIdeal

/-- A positive domain has a positive restriction on which the widths tend
to infinity along the retained indices. -/
theorem positive_rows {A : Set (Set ℕ)} {C : ℕ → Set ℕ} {Y D : Set ℕ}
    (ha : ADFamily A) (hc : ∀ n, (C n).Finite) (hl : ∀ i, {n | i ∈ C n}.Finite)
    (disjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hy : Positive (generatedMod (blockWidth C) A) (domain C Y D)) :
    ∃ E ⊆ D, grows C Y E ∧ Positive (generatedMod (blockWidth C) A) (domain C Y E) := by
  let J := generatedMod (blockWidth C) A
  have proper : J.IsProper := fun h => hy (J.subset_small h fun _ _ => trivial)
  have hj : Admissible (blockWidth C) :=
    blockWidth_admissible fun h => proper (le_generatedMod _ A _ h)
  have hp : PositivePseudointersections J := by
    have h := (adMod_active hj ha).generatedMod_pPlus hj
      (blockWidth_fsigma hc).positivePseudointersections
    rw [generatedMod_active] at h
    exact h
  let W (r : ℕ) := {x ∈ domain C Y D | ∀ n, x ∈ C n → r < (Y ∩ C n).ncard}
  have dec : Antitone W :=
    fun _ _ le _ m => ⟨m.1,fun n hn => le.trans_lt (m.2 n hn)⟩
  have loss (r : ℕ) : (blockWidth C).Small (· ∈ (domain C Y D \ W r : Set ℕ)) := by
    refine ⟨r,fun n => ?_⟩
    change ((domain C Y D \ W r) ∩ C n).encard ≤ (r : ENat)
    by_cases low : (Y ∩ C n).ncard ≤ r
    · have fin : (Y ∩ C n).Finite := (hc n).subset inter_subset_right
      have sub : (domain C Y D \ W r) ∩ C n ⊆ Y ∩ C n := fun _ m => ⟨m.1.1.1,m.2⟩
      apply (encard_le_encard sub).trans
      rw [← fin.cast_ncard_eq]
      exact Nat.cast_le.mpr low
    have empty : (domain C Y D \ W r) ∩ C n = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨⟨hx,miss⟩,hn⟩
      refine miss ⟨hx,fun i hi => ?_⟩
      by_cases eq : i = n
      · subst i
        exact lt_of_not_ge low
      exact (disjoint_left.mp (disjoint eq) hi hn).elim
    simp [empty]
  have pos (r : ℕ) : Positive J (W r) := by
    intro small
    apply hy
    apply J.subset_small (J.union_small (le_generatedMod _ A _ (loss r)) small)
    exact fun _ m => or_iff_not_imp_right.mpr fun h => ⟨m,h⟩
  obtain ⟨Z,hz,almost⟩ := hp W dec pos
  let E := {n ∈ D | (Z ∩ C n).Nonempty}
  refine ⟨E,fun _ m => m.1,?_,?_⟩
  · intro r
    apply ((almost r).biUnion fun x _ => hl x).subset
    rintro n ⟨⟨_,x,hx,hn⟩,low⟩
    exact mem_iUnion₂.mpr ⟨x,⟨hx,fun m => (m.2 n hn).not_ge low⟩,hn⟩
  · intro small
    apply hz
    have adm : Admissible J := generatedMod_admissible hj proper
    apply J.subset_small (J.union_small (adm.finite_small (almost 0)) small)
    intro x hx
    by_cases m : x ∈ W 0
    · obtain ⟨n,hd,hn⟩ := mem_iUnion₂.mp m.1.2
      exact Or.inr ⟨m.1.1,mem_iUnion₂.mpr ⟨n,⟨hd,x,hx,hn⟩,hn⟩⟩
    exact Or.inl ⟨hx,m⟩

end InfinitaryCombinatorics.MADTheory.BlockRows
