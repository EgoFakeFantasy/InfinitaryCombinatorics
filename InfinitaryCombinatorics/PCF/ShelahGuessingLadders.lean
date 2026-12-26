import InfinitaryCombinatorics.PCF.ShelahGuessingLocal
import InfinitaryCombinatorics.Principles.ShelahGuessing.Avoidance

/-! # Failure of local guessing and almost disjoint ladders under GCH

The two directions have separate arithmetic hypotheses in the
underlying combinatorial results. GCH supplies these and the required
meeting family through the existing pp formulation of SSH.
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

theorem ladders_iff_not_pr_of_gch
    (gch : ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → 2 ^ κ = Order.succ κ) (hc : ℵ₁ ≤ χ) :
    StrongADLadders χ ↔ ¬ Pr (Order.succ χ) ℵ₁ := by
  have inf := aleph0_lt_aleph_one.le.trans hc
  have ch := succ_countable_power le_rfl (gch ℵ₀ le_rfl)
  rw [succ_aleph0] at ch
  exact ladders_iff_not_pr hc ((shelahStrong_of_gch gch).meeting hc)
    (succ_countable_power inf (gch χ inf)) (ch.trans_lt (hc.trans_lt (Order.lt_succ _)))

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
