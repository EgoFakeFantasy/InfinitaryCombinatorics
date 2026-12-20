import InfinitaryCombinatorics.InnerModel.NativeInclusion
import InfinitaryCombinatorics.MAD.PsiTableSSH
import InfinitaryCombinatorics.MAD.PsiStarLists

/-! # Countable supports for Ψ-spaces from an object derivation

The combinatorial input is the value of inclusion cofinality at ω,
including when the family has singular size. The topology and its
arbitrary open covers are those of the original Ψ-space library.
-/

namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC.SetTheory.Definitional.Project
open Set Cardinal YesMetaZFC PCF Invariants TBE TBE.PsiSpace TBE.PsiSpace.Stars

variable {A : Set (Set ℕ)} {d : Test}

theorem countable_support (no : ¬ HasInnerMeasurable.{0}) {X : Type} (hx : ℵ₀ < #X) :
    supportCof X = if (#X).ord.cof ≤ ℵ₀ then Order.succ #X else #X :=
  inclusion_native_iff.mp
    (FirstOrderSemantics.sound_l (nativeModels no) inclusion_derives) X ℵ₀ le_rfl hx

theorem star_threshold (no : ¬ HasInnerMeasurable.{0})
    (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    Ordinary d (PsiSpace A) ↔ #A < threshold d := by
  have e := countable_support no (hc.trans_le (Ordinal.cof_ord_le _))
  rw [ite_eq_right hc.not_ge] at e
  exact ordinary_iff_of_support ha e.le

theorem psi_stars (no : ¬ HasInnerMeasurable.{0})
    (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    (Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber) ∧
    (Ordinary .hurewicz (PsiSpace A) ↔ #A < boundingNumber) :=
  ⟨star_threshold no ha hc, star_threshold no ha hc⟩

/-- The constructed witness has size exactly 𝔟. Maximality is neither
required nor asserted after thinning the original MAD family. -/
theorem tsaban_witness (no : ¬ HasInnerMeasurable.{0}) (bd : boundingNumber < dominatingNumber) :
    ∃ A, R0.AlmostDisjoint A ∧ #A = boundingNumber ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A) :=
  separation_at_bounding (support_at_bounding (ssh no)) bd

theorem tsaban (no : ¬ HasInnerMeasurable.{0}) :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber :=
  tsaban_2_6 (ssh no)

theorem finite_table_product (no : ¬ HasInnerMeasurable.{0}) :
    (∀ X : Type, Infinite X → #X ≤ 𝔠 → Order.cof (Table X) = dominatingNumber * #X) ↔
      ∃ n : ℕ, 𝔠 = Order.succ^[n] dominatingNumber :=
  table_product_iff (ssh no)

theorem innerMeasurable_of_star_gap (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof)
    (ok : Ordinary d (PsiSpace A)) (fail : ¬ Strong d (PsiSpace A)) :
    HasInnerMeasurable.{0} :=
  innerMeasurable_of_not_ssh fun h => fail ((ordinary_iff_strong h ha hc).mp ok)

theorem innerMeasurable_of_missing_space (bd : boundingNumber < dominatingNumber)
    (fail : ¬ ∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) : HasInnerMeasurable.{0} :=
  innerMeasurable_of_not_ssh fun h => fail ((tsaban_2_6 h).mpr bd)

end InfinitaryCombinatorics.DoddJensen
