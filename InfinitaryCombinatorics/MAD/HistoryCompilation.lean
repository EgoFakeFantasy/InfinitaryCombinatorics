import InfinitaryCombinatorics.MAD.HistoryRecursion
import InfinitaryCombinatorics.PCF.TimedSSH

/-!
# Compiling countable histories to a fixed product

Every stage uses the same two index types, one for countable tables
and one for the 𝔟 tests on a table. Thus the final bound is a product
of three known cardinals and does not require regularity of μ.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set Cardinal Invariants
universe u
variable {k : Kind} {Q : Type u} {D : Q → Test k} {μ : Cardinal.{0}}

/-- Enumerate a cofinal family of countable subsets, including a table
for the empty set when there are no earlier coordinates. -/
theorem tables_of_countableCof {E : Type} (size : #E ≤ μ) (big : ℵ₀ < μ)
    (cof : PCF.countableCof μ ≤ μ) : Tables μ.ord.ToType E := by
  classical
  have le : #(univ : Set E) ≤ μ := by simpa using size
  obtain ⟨F,num,sz,hit⟩ := PCF.countable_tables_on (big.trans (Order.lt_succ μ))
    (univ : Set E) fun high => Order.lt_succ_iff.mpr ((PCF.countableCof_mono high.le le).trans cof)
  have small : #F ≤ μ := Order.lt_succ_iff.mp num
  obtain ⟨t,ht,_⟩ := hit ∅ (empty_subset _) countable_empty.le_aleph0
  let : Nonempty F := ⟨⟨t,ht⟩⟩
  obtain ⟨e⟩ : Nonempty (F ↪ μ.ord.ToType) := small.trans_eq (mk_ord_toType _).symm
  let g := Function.invFun e
  refine ⟨fun b => (g b).val,fun b =>
    le_aleph0_iff_set_countable.mp (sz _ (g b).property).2,?_⟩
  intro S cnt
  obtain ⟨a,ha,sub⟩ := hit S (subset_univ S) cnt.le_aleph0
  obtain ⟨b,hb⟩ := Function.invFun_surjective e.injective (⟨a,ha⟩ : F)
  refine ⟨b,?_⟩
  change S ⊆ (Function.invFun e b).val
  rw [hb]
  exact sub

namespace Protocol
variable {I : Type} [LinearOrder I] [WellFoundedLT I] (P : Protocol D I)

/-- Compile arbitrary history dependence with a countable determining
set local to each legal history. All indices and spaces are small. -/
theorem compile (deps : P.CountableHistory) (size : #I ≤ μ)
    (big : boundingNumber ≤ μ) (cof : PCF.countableCof μ ≤ μ) :
    P.Compiled μ := by
  have hi := aleph0_lt_boundingNumber.trans_le big
  have budget (A : Type) (le : #A ≤ μ) : #(A × Slot μ.ord.ToType) ≤ μ := by
    simp only [Slot,BitIndex,mk_prod,lift_id,mk_ord_toType]
    exact mul_le_of_le hi.le le (mul_le_of_le hi.le le_rfl big)
  refine P.compile_of_tables deps ?_ (budget I size)
  intro i
  have le : #(Iio i) ≤ #I := mk_le_of_injective Subtype.val_injective
  exact tables_of_countableCof (budget (Iio i) (le.trans size)) hi cof

theorem compile_of_ssh (deps : P.CountableHistory) (size : #I ≤ μ)
    (big : boundingNumber ≤ μ) (high : ℵ₀ < μ.ord.cof) (ssh : PCF.ShelahStrong.{0}) :
    P.Compiled μ := by
  apply P.compile deps size big
  exact ((ssh.countable_formula _ (aleph0_lt_boundingNumber.trans_le big)).trans
    (ite_eq_right high.ne')).le

end Protocol

abbrev OmegaOne := (ℵ₁ : Cardinal.{0}).ord.ToType

theorem countableCof_aleph_one_le : PCF.countableCof (ℵ₁ : Cardinal.{0}) ≤ ℵ₁ := by
  apply Order.lt_succ_iff.mp
  exact PCF.countableCof_lt_of_high_cof (isRegular_succ aleph0_lt_aleph_one.le)
    (Order.lt_succ _) (aleph0_lt_aleph_one.trans_eq isRegular_aleph_one.cof_ord.symm)
    (fun _ lt high => False.elim (lt.not_ge (aleph_one_le_iff.mpr high)))

/-- At length ω₁ every earlier history is countable. Neither the
locality assumption nor any hypothesis about SSH is needed. -/
theorem Protocol.compile_omega_one (P : Protocol D OmegaOne) (big : boundingNumber ≤ ℵ₁) :
    P.Compiled ℵ₁ := by
  refine P.compile ?_ (mk_ord_toType _).le big countableCof_aleph_one_le
  apply P.countableHistory_of_countable_initial
  intro i
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (lt_ord.mp
    (Ordinal.typein_lt_self i)))

end InfinitaryCombinatorics.MADTheory.History
