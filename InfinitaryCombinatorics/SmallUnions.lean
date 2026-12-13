import Mathlib.SetTheory.Cardinal.Regular

/-! Two union bounds valid at singular cardinals. -/
namespace InfinitaryCombinatorics.SmallUnions
open Set Cardinal
universe u
variable {V : Type u} {κ : Cardinal.{u}}

theorem belowCofinality {I : Type u} (hi : #I < κ.ord.cof) (hk : ℵ₀ ≤ κ)
    (a : I → Set V) (ha : ∀ i, #(a i) < κ) : #(⋃ i, a i) < κ :=
  (mk_iUnion_le a).trans_lt (mul_lt_of_lt hk (hi.trans_le (Ordinal.cof_ord_le _))
    (iSup_lt_of_lt_cof_ord hi ha))

theorem uniform {I : Type u} (hi : #I < κ) (hk : ℵ₀ ≤ κ)
    (a : I → Set V) {μ : Cardinal.{u}} (hm : μ < κ) (ha : ∀ i, #(a i) ≤ μ) :
    #(⋃ i, a i) < κ :=
  (mk_iUnion_le a).trans_lt (mul_lt_of_lt hk hi ((ciSup_le' ha).trans_lt hm))

end InfinitaryCombinatorics.SmallUnions
