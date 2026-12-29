import InfinitaryCombinatorics.PCF.TimedCofObstruction

/-!
# Earlier tables from the countable covering formula

At a regular limit, the formula keeps every earlier inclusion
cofinality strictly below the ambient cardinal. At a successor only
the predecessor has to be tested. Its countable cofinality would
already preclude the stronger conclusion by König's lower bound.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal
universe u
variable {ν ρ χ : Cardinal.{u}}

theorem countableCof_mono (big : ℵ₀ ≤ ρ) (le : ρ ≤ χ) :
    countableCof ρ ≤ countableCof χ :=
  (countableCof_le_iff_cover big).mpr
    (((countableCof_le_iff_cover (big.trans le)).mp le_rfl).pullback
      ((mk_ord_toType _).trans_le (le.trans_eq (mk_ord_toType _).symm)))

theorem early_cofinal_tables_succ_iff (big : ℵ₀ < χ) :
    EarlyCofinalTables (Order.succ χ) ↔ countableCof χ = χ := by
  have reg := isRegular_succ big.le
  have high := (aleph_one_le_iff.mpr big).trans_lt (Order.lt_succ _)
  constructor
  · intro h
    have le := Order.lt_succ_iff.mp (h.bound reg high (Order.lt_succ _) big)
    exact le_antisymm le ((mk_ord_toType χ).symm.trans_le
      (fixedSets_cof_base le_rfl (big.trans_eq (mk_ord_toType χ).symm)))
  intro eq
  refine early_cofinal_tables reg (aleph0_lt_aleph_one.trans high) ?_
  intro ρ lt hr
  exact Order.lt_succ_iff.mpr
    ((countableCof_mono hr.le (Order.lt_succ_iff.mp lt)).trans_eq eq)

/-- The cofinality condition at a successor is necessary for inclusion
cofinality of the earlier tables. -/
theorem EarlyCofinalTables.uncountable_cof_of_succ (h : EarlyCofinalTables (Order.succ χ))
    (big : ℵ₀ < χ) : ℵ₀ < χ.ord.cof := by
  by_contra! low
  have eq := mk_ord_toType χ
  have jump := fixedSets_cof_jump (X := Point χ) le_rfl (big.trans_eq eq.symm)
    (by rw [eq]; exact low)
  have strict : χ < countableCof χ := eq.symm.trans_lt jump
  exact strict.ne ((early_cofinal_tables_succ_iff big).mp h).symm

theorem CountableCoverFormula.early_tables_limit (h : CountableCoverFormula.{u})
    (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (hu : ℵ₀ < ν) :
    EarlyCofinalTables ν := by
  refine early_cofinal_tables reg hu ?_
  intro ρ lt big
  rw [h ρ big]
  split
  · exact lim.succ_lt lt
  exact lt

theorem CountableCoverFormula.early_tables_succ (h : CountableCoverFormula.{u})
    (cf : ℵ₀ < χ.ord.cof) : EarlyCofinalTables (Order.succ χ) := by
  have big := cf.trans_le (Ordinal.cof_ord_le χ)
  exact (early_cofinal_tables_succ_iff big).mpr ((h χ big).trans (ite_eq_right cf.ne'))

theorem CountableCoverFormula.early_tables_succ_iff (h : CountableCoverFormula.{u})
    (big : ℵ₀ < χ) : EarlyCofinalTables (Order.succ χ) ↔ ℵ₀ < χ.ord.cof :=
  ⟨fun tables => tables.uncountable_cof_of_succ big,h.early_tables_succ⟩

theorem CountableCoverFormula.timedG_limit (h : CountableCoverFormula.{u})
    (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (hu : ℵ₀ < ν) :
    TimedG ν :=
  (h.early_tables_limit reg lim hu).timedG

theorem CountableCoverFormula.g_of_uncountable_cof (h : CountableCoverFormula.{u})
    (cf : ℵ₀ < χ.ord.cof) : ShelahGuessing.G χ :=
  (h.early_tables_succ cf).timedG

theorem ShelahStrong.early_tables_limit (h : ShelahStrong.{u})
    (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (hu : ℵ₀ < ν) :
    EarlyCofinalTables ν :=
  h.countable_formula.early_tables_limit reg lim hu

theorem ShelahStrong.early_tables_succ (h : ShelahStrong.{u})
    (cf : ℵ₀ < χ.ord.cof) : EarlyCofinalTables (Order.succ χ) :=
  h.countable_formula.early_tables_succ cf

theorem ShelahStrong.timedG_limit (h : ShelahStrong.{u})
    (reg : ν.IsRegular) (lim : Order.IsSuccLimit ν) (hu : ℵ₀ < ν) :
    TimedG ν :=
  (h.early_tables_limit reg lim hu).timedG

theorem ShelahStrong.g_of_uncountable_cof (h : ShelahStrong.{u})
    (cf : ℵ₀ < χ.ord.cof) : ShelahGuessing.G χ :=
  (h.early_tables_succ cf).timedG

end InfinitaryCombinatorics.PCF
