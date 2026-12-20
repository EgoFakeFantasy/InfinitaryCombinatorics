import InfinitaryCombinatorics.MAD.PsiStarCofinality
import InfinitaryCombinatorics.PCF.FixedPointCovering

/-! # Star selection and countable supports under SSH

Theorem 1.10(4) and Corollary 2.6 of Tsaban (arXiv:1405.7208).
For uncountable families of countable cofinality the inclusion
cofinality jumps. The obstruction at size |A| then does not apply.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF
variable {A : Set (Set ℕ)} {X : Type} {d : Test}

variable (ssh : ShelahStrong.{0})
include ssh

theorem support_formula (hx : ℵ₀ < #X) :
    supportCof X = if (#X).ord.cof ≤ ℵ₀ then Order.succ #X else #X :=
  ssh.ssh_inclusion_cof le_rfl hx

theorem support_of_cof (hc : ℵ₀ < (#X).ord.cof) : supportCof X = #X := by
  rw [support_formula ssh (hc.trans_le (Ordinal.cof_ord_le _)), ite_eq_right hc.not_ge]

theorem ordinary_iff_of_cof (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    Ordinary d (PsiSpace A) ↔ #A < threshold d :=
  ordinary_iff_of_support ha (support_of_cof ssh hc).le

theorem ordinary_iff_strong (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    Ordinary d (PsiSpace A) ↔ Strong d (PsiSpace A) :=
  (ordinary_iff_of_cof ssh ha hc).trans (strong_iff ha.1).symm

theorem star_menger_iff (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    Ordinary .menger (PsiSpace A) ↔ #A < dominatingNumber :=
  ordinary_iff_of_cof ssh ha hc

theorem star_hurewicz_iff (ha : ADFamily A) (hc : ℵ₀ < (#A).ord.cof) :
    Ordinary .hurewicz (PsiSpace A) ↔ #A < boundingNumber :=
  ordinary_iff_of_cof ssh ha hc

/-- A genuine gap between ordinary and strong selection for a single
test requires a family strictly above its threshold of countable
cofinality. -/
theorem gap_cofinality (ha : ADFamily A) (ok : Ordinary d (PsiSpace A))
    (fail : ¬ Strong d (PsiSpace A)) :
    threshold d < #A ∧ (#A).ord.cof = ℵ₀ := by
  have le := le_of_not_gt fun h => fail ((strong_iff ha.1).mpr h)
  have lo := (threshold_bounds d).1.trans_le le
  have cf : (#A).ord.cof ≤ ℵ₀ :=
    le_of_not_gt fun hc => fail ((ordinary_iff_strong ssh ha hc).mp ok)
  refine ⟨le.lt_of_ne fun e => ?_,
    le_antisymm cf (isRegular_cof (isSuccLimit_ord lo.le)).aleph0_le⟩
  exact (threshold_cofinality d).not_ge (e.symm ▸ cf)

theorem support_at_bounding (X : Type) (e : #X = boundingNumber) :
    supportCof X ≤ #X :=
  (support_of_cof ssh (X := X) (by rw [e]; exact threshold_cofinality .hurewicz)).le

/-- Corollary 2.6, including the converse. -/
theorem tsaban_2_6 :
    (∃ A, R0.AlmostDisjoint A ∧ Strong .menger (PsiSpace A) ∧
      ¬ Ordinary .hurewicz (PsiSpace A)) ↔ boundingNumber < dominatingNumber :=
  separation_iff_of_support (support_at_bounding ssh)

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
