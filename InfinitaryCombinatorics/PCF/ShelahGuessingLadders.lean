import InfinitaryCombinatorics.PCF.ShelahGuessingLocal
import InfinitaryCombinatorics.PCF.SubsetPowers
import InfinitaryCombinatorics.Principles.ShelahGuessing.Avoidance

/-! # Failure of local guessing and almost disjoint ladders under countable covers

The two directions have separate arithmetic hypotheses in the
underlying combinatorial results. A small continuum and the countable
cover formula supply both, including under pp-SSH. The GCH result is
retained as a specialization.
-/

namespace InfinitaryCombinatorics.PCF

open Cardinal ShelahGuessing
universe u
variable {χ : Cardinal.{u}}

theorem shelahStrong_of_gch (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ) :
    ShelahStrong.{u} := by
  intro κ hs
  refine le_antisymm ((ppAt_bounds hs le_rfl).2.trans ?_) (ppAt_bounds hs le_rfl).1
  exact (power_le_power_left hs.pos.ne' hs.cof_ord_lt.le).trans_eq
    ((power_self_eq hs.aleph0_le).trans (gch κ hs.aleph0_le))

theorem succ_countable_power (hc : ℵ₀ ≤ χ) (gch : 2 ^ χ = Order.succ χ) :
    Order.succ χ ^ (ℵ₀ : Cardinal.{u}) = Order.succ χ := by
  rw [← gch,← power_mul,mul_eq_left hc hc aleph0_pos.ne']

/-- The countable instances of the inclusion formula determine the
countable power at every uncountable regular cardinal. -/
theorem CountableCoverFormula.regular_power (h : CountableCoverFormula.{u})
    {μ : Cardinal.{u}} (hr : μ.IsRegular) (hu : ℵ₀ < μ) :
    μ ^ (ℵ₀ : Cardinal.{u}) = max μ (2 ^ (ℵ₀ : Cardinal.{u})) := by
  have eq := power_eq_cof_max (X := Point μ) le_rfl (hu.trans_eq (mk_ord_toType _).symm)
  have cov := h μ hu
  rw [hr.cof_ord,ite_eq_right hu.ne'] at cov
  unfold countableCof at cov
  rw [cov,Point,mk_ord_toType] at eq
  exact eq

/-- For χ⁺ the two countable-power hypotheses follow from the small
continuum bound and the countable cover formula alone. -/
theorem CountableCoverFormula.ladders_iff_not_pr (h : CountableCoverFormula.{u})
    (hc : ℵ₁ ≤ χ) (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) :
    StrongADLadders χ ↔ ¬ Pr (Order.succ χ) ℵ₁ := by
  have hu := aleph0_lt_aleph_one.le.trans hc
  refine ShelahGuessing.ladders_iff_not_pr hc (h.meeting hc) ?_ ?_
  · exact (h.regular_power (isRegular_succ hu) (hu.trans_lt (Order.lt_succ _))).trans
      (max_eq_left small.le)
  · rw [h.regular_power isRegular_aleph_one aleph0_lt_aleph_one]
    exact max_lt (hc.trans_lt (Order.lt_succ _)) small

theorem ShelahStrong.ladders_iff_not_pr (ssh : ShelahStrong.{u})
    (hc : ℵ₁ ≤ χ) (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) :
    StrongADLadders χ ↔ ¬ Pr (Order.succ χ) ℵ₁ :=
  ssh.countable_formula.ladders_iff_not_pr hc small

theorem CountableCoverFormula.no_weakSquare_of_ladders (h : CountableCoverFormula.{u})
    (hc : ℵ₁ ≤ χ) (small : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    (ad : StrongADLadders χ) : ¬ WeakSquare χ :=
  no_weakSquare_of_not_pr hc (h.meeting hc) (ad.not_pr hc small)

theorem ladders_iff_not_pr_of_gch
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ) (hc : ℵ₁ ≤ χ) :
    StrongADLadders χ ↔ ¬ Pr (Order.succ χ) ℵ₁ := by
  apply (shelahStrong_of_gch gch).ladders_iff_not_pr hc
  rw [gch ℵ₀ le_rfl,succ_aleph0]
  exact hc.trans_lt (Order.lt_succ _)

/-- The singular countable-cofinality case, with the negated
principle on the left. -/
theorem not_pr_iff_ladders
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)
    (hs : χ.IsSingular) (cf : χ.ord.cof = ℵ₀) :
    ¬ Pr (Order.succ χ) ℵ₁ ↔ StrongADLadders χ :=
  (ladders_iff_not_pr_of_gch gch (aleph_one_le_iff.mpr (cf.symm.trans_lt hs.cof_ord_lt))).symm

theorem no_weakSquare_of_ladders
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ)
    (hc : ℵ₁ ≤ χ) (h : StrongADLadders χ) : ¬ WeakSquare χ :=
  no_weakSquare_of_not_pr hc ((shelahStrong_of_gch gch).meeting hc)
    ((ladders_iff_not_pr_of_gch gch hc).mp h)

end InfinitaryCombinatorics.PCF
