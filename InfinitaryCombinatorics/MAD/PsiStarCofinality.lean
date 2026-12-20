import InfinitaryCombinatorics.MAD.PsiStarThresholds
import InfinitaryCombinatorics.Invariants.Cofinality

/-! # The support needed for the star-selection separation

Tsaban, *Combinatorial aspects of selective star covering properties in
Ψ-spaces*, Corollary 2.6. For the implication constructing a space it
suffices to know the support bound at 𝔟 alone. In the other direction
no support hypothesis is needed.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF
variable {A : Set (Set ℕ)} {X : Type} {d : Test}

theorem separation_bounds (ad : ADFamily A)
    (m : Strong .menger (PsiSpace A)) (h : ¬ Ordinary .hurewicz (PsiSpace A)) :
    boundingNumber ≤ #A ∧ #A < dominatingNumber := by
  refine ⟨le_of_not_gt fun l => h ?_, (strong_star_menger_iff ad).mp m⟩
  exact ((strong_star_hurewicz_iff ad).mpr l).ordinary

/-- The witness attains the lower bound. It is an almost disjoint
family obtained by thinning a MAD family, with no maximality claim. -/
theorem separation_at_bounding
    (support : ∀ X : Type, #X = boundingNumber → supportCof X ≤ #X)
    (bd : boundingNumber < dominatingNumber) :
    ∃ A, R0.AlmostDisjoint A ∧ #A = boundingNumber ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A) := by
  obtain ⟨M, hm, _⟩ := MADTheory.exists_minimum_mad_nat
  obtain ⟨A, sub, e⟩ := le_mk_iff_exists_subset.mp (boundingNumber_le_mad_card hm)
  have ad := ADFamily.mono hm.1.2 sub
  have inf : A.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (aleph0_lt_boundingNumber.le.trans_eq e.symm))
  exact ⟨A, ⟨inf, ad⟩, e, (strong_star_menger_iff ad).mpr (e.trans_lt bd),
    no_star_hurewicz ad e.ge (support A e)⟩

theorem separation_iff_of_support
    (support : ∀ X : Type, #X = boundingNumber → supportCof X ≤ #X) :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber := by
  constructor
  · rintro ⟨A, ad, m, h⟩
    obtain ⟨lo, hi⟩ := separation_bounds ad.2 m h
    exact lo.trans_lt hi
  intro bd
  obtain ⟨A, ad, _, h⟩ := separation_at_bounding support bd
  exact ⟨A, ad, h⟩

theorem threshold_cofinality (d : Test) : ℵ₀ < (threshold d).ord.cof := by
  cases d with
  | menger => exact aleph0_lt_boundingNumber.trans_le boundingNumber_le_cof_dominatingNumber
  | hurewicz => exact aleph0_lt_boundingNumber.trans_eq boundingNumber_regular.cof_ord.symm

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
