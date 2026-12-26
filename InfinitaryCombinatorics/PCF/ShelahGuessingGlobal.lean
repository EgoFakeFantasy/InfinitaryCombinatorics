import InfinitaryCombinatorics.PCF.ShelahGuessingCover
import InfinitaryCombinatorics.Principles.ShelahGuessing.Global

/-! # Local guessing at arbitrary heights under the Strong Hypothesis -/

namespace InfinitaryCombinatorics.PCF

open Cardinal ShelahGuessing
universe u
variable {κ μ : Cardinal.{u}}

theorem CountableCoverFormula.pr (h : CountableCoverFormula.{u})
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : Pr μ κ :=
  pr_of_meeting aleph0_lt_aleph_one.le hk hm hc (fun _ hr _ => h.meeting hr)

/-- The original pp formulation, with no assumption on the cofinality of μ. -/
theorem ShelahStrong.pr (h : ShelahStrong.{u})
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : Pr μ κ :=
  h.countable_formula.pr hk hm hc

theorem ShelahStrong.pr_aleph_two (h : ShelahStrong.{u}) (hm : ℵ_ 2 < μ) :
    Pr μ (ℵ_ 2) := by
  have htwo : (ℵ_ 2 : Cardinal.{u}) = Order.succ ℵ₁ := by
    simpa only [one_add_one_eq_two] using (succ_aleph (1 : Ordinal.{u})).symm
  have hk : (ℵ₁ : Cardinal.{u}) < ℵ_ 2 := htwo ▸ Order.lt_succ _
  apply h.pr hk hm
  rw [htwo,(isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
  exact aleph0_lt_aleph_one.trans (Order.lt_succ _)

end InfinitaryCombinatorics.PCF
