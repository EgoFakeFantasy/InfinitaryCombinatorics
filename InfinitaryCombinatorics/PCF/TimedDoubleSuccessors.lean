import InfinitaryCombinatorics.PCF.TimedSSH

/-!
# Testing the countable covering formula at double successors

It is enough to test the earlier inclusion-cofinal tables at ρ⁺⁺ for
singular ρ of cofinality ω. The obstruction at all other cardinals
reduces to a smaller base of this form.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal
universe u

/-- The single jump bound read off at the second successor. -/
theorem EarlyCofinalTables.jump {ρ : Cardinal.{u}} (h : EarlyCofinalTables
    (Order.succ (Order.succ ρ))) (hs : ρ.IsSingular) (cf : ρ.ord.cof = ℵ₀) :
    countableCof ρ = Order.succ ρ := by
  have big := cf.symm.trans_lt hs.cof_ord_lt
  have eq := (early_cofinal_tables_succ_iff (big.trans (Order.lt_succ _))).mp h
  have le := (countableCof_mono big.le (Order.le_succ _)).trans_eq eq
  have lower := fixedSets_cof_jump (X := Point ρ) le_rfl
    (big.trans_eq (mk_ord_toType ρ).symm) (by rw [mk_ord_toType,cf])
  exact le.antisymm (Order.succ_le_iff.mpr ((mk_ord_toType ρ).symm.trans_lt lower))

theorem countable_formula_iff_double_successors :
    CountableCoverFormula.{u} ↔
      ∀ ρ : Cardinal.{u}, ρ.IsSingular → ρ.ord.cof = ℵ₀ →
        EarlyCofinalTables (Order.succ (Order.succ ρ)) := by
  constructor
  · intro h ρ hs _
    have reg := isRegular_succ hs.aleph0_le
    exact h.early_tables_succ ((hs.aleph0_le.trans_lt (Order.lt_succ ρ)).trans_eq reg.cof_ord.symm)
  intro tests χ big
  split
  next cf =>
    exact (tests χ ⟨big.le,(cf.trans_lt big).ne⟩ cf).jump
        ⟨big.le,(cf.trans_lt big).ne⟩ cf
  next ne =>
    apply (early_cofinal_tables_succ_iff big).mp
    apply (early_cofinal_tables_iff_singular (isRegular_succ big.le)
        ((aleph_one_le_iff.mpr big).trans_lt (Order.lt_succ _))).mpr
    intro ρ lt hs cf
    have strict := (Order.lt_succ_iff.mp lt).lt_of_ne (fun eq => ne (eq ▸ cf))
    rw [(tests ρ hs cf).jump hs cf]
    exact Order.lt_succ_iff.mpr (Order.succ_le_iff.mpr strict)

/-- The countable tests leave precisely the uncountable-cofinality
part of the library's pseudopower hypothesis as a separate input. -/
theorem shelahStrong_iff_double_successors_and_uncountable :
    ShelahStrong.{u} ↔
      (∀ ρ : Cardinal.{u}, ρ.IsSingular → ρ.ord.cof = ℵ₀ →
        EarlyCofinalTables (Order.succ (Order.succ ρ))) ∧
      ∀ ρ : Cardinal.{u}, ρ.IsSingular → ℵ₀ < ρ.ord.cof →
        pseudopower ρ = Order.succ ρ :=
  shelahStrong_iff_countable_and_uncountable.trans
    (and_congr_left' countable_formula_iff_double_successors)

end InfinitaryCombinatorics.PCF
