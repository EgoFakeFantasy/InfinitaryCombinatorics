import InfinitaryCombinatorics.MAD.PsiStarObstructions

/-!
# Thresholds and separation examples

Tsaban, Corollaries 1.3 and 1.11 (finite indices), Example 2.5.
Only the indicated cofinality bound is used, not a global singular
cardinals hypothesis. No maximality is required of the given family.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF

variable {A : Set (Set ℕ)} {d : Test}

theorem finite_index_support {X : Type} (n : ℕ) (e : #X = ℵ_ (n : Ordinal)) :
    supportCof X ≤ #X := by
  have hx : ℵ₀ ≤ #X := (aleph0_le_aleph _).trans_eq e.symm
  have descend (i : ℕ) (l : ℵ_ (i : Ordinal) ≤ #X)
      (cover : CoverBound X (ℵ_ (i : Ordinal)) (ℵ_ (i : Ordinal)) 2 #X) :
      CoverBound X ℵ₀ ℵ₀ 2 #X := by
    induction i with
    | zero => simpa only [Nat.cast_zero,aleph_zero] using cover
    | succ i ih =>
      rw [Nat.cast_succ,← succ_aleph] at l cover
      have lt := Order.succ_le_iff.mp l
      exact ih lt.le (cover.of_succ_blocks (aleph0_le_aleph _) lt lt)
  have init : CoverBound X (ℵ_ (n : Ordinal)) (ℵ_ (n : Ordinal)) 2 #X := by
    refine ⟨{Set.univ},?_,?_,?_⟩
    · simpa using one_lt_aleph0.le.trans hx
    · intro C cm
      obtain rfl := mem_singleton_iff.mp cm
      simpa only [mk_univ] using e.le
    intro S _
    exact ⟨{Set.univ},Subset.rfl,by simp,by simp⟩
  unfold supportCof
  rw [fixedSets_cof le_rfl hx]
  exact (covSize_spec le_rfl one_lt_two).2 (descend n e.ge init)

theorem ordinary_finite_index_iff (ha : ADFamily A) (n : ℕ) (e : #A = ℵ_ (n : Ordinal)) :
    Ordinary d (PsiSpace A) ↔ #A < threshold d :=
  ordinary_iff_of_support ha (finite_index_support n e)

theorem no_star_menger_continuum (ha : ADFamily A) (e : #A = 𝔠) :
    ¬ Ordinary .menger (PsiSpace A) := by
  letI : Infinite A := aleph0_le_mk_iff.mp (aleph0_lt_continuum.le.trans_eq e.symm)
  have h : TableFamily .menger (univ : Set (Table A)) :=
    fun g => ⟨g,mem_univ _,fun _ => Finset.Subset.refl _⟩
  apply obstruction (d := .menger) ha (dominating_le_continuum.trans_eq e.symm)
  refine h.support_bound.trans ?_
  simp only [mk_univ,Table,mk_arrow,lift_id,mk_finset_of_infinite,mk_nat,e,
    continuum_power_aleph0,le_refl]

theorem strong_hurewicz_of_b_eq_c (ha : ADFamily A) (h : Ordinary .menger (PsiSpace A))
    (bc : boundingNumber = 𝔠) : Strong .hurewicz (PsiSpace A) := by
  rw [strong_star_hurewicz_iff ha,bc]
  have le : #A ≤ 𝔠 := by
    simpa only [mk_set,mk_nat,two_power_aleph0] using
      (show #A ≤ #(Set ℕ) from mk_le_of_injective Subtype.val_injective)
  exact lt_of_le_of_ne le fun e => no_star_menger_continuum ha e h

/-- Example 2.5. Start from an arbitrary minimum MAD and thin to ℵ₁. -/
theorem strong_menger_not_star_hurewicz (b : boundingNumber = ℵ₁)
    (lt : ℵ₁ < dominatingNumber) :
    ∃ A, R0.AlmostDisjoint A ∧ #A = ℵ₁ ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A) := by
  obtain ⟨M,hm,_⟩ := MADTheory.exists_minimum_mad_nat
  obtain ⟨A,sub,e⟩ := le_mk_iff_exists_subset.mp (b.symm.trans_le (boundingNumber_le_mad_card hm))
  have ad := ADFamily.mono hm.1.2 sub
  have inf : A.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (aleph0_lt_aleph_one.le.trans_eq e.symm))
  refine ⟨A,⟨inf,ad⟩,e,(strong_star_menger_iff ad).mpr (e.trans_lt lt),?_⟩
  apply no_star_hurewicz ad (b.trans e.symm).le
  exact finite_index_support 1 (by simpa only [Nat.cast_one] using e)

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
