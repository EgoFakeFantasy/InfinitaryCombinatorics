import InfinitaryCombinatorics.PCF.MeetingThrough
import InfinitaryCombinatorics.Principles.ShelahGuessing.Global

/-!
# Local pseudopower obstructions to global guessing

The meeting argument uses only cardinals strictly below the height μ.
The first possible singular obstruction of cofinality ℵ₁ is at least
ℵ_{ω₁}, so the endpoint itself is allowed as a guessing height.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal
universe u

variable {κ μ L : Cardinal.{u}}

/-- Each initial segment uses only the nonstationarity bounds through
its own cardinality. In particular μ may be singular. -/
theorem pr_of_nonstationary_pp
    (quiet : ∀ L < μ, L.IsSingular → L.ord.cof = ℵ₁ → ¬ IsStationary (highCountablePp L))
    (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof) : ShelahGuessing.Pr μ κ := by
  apply ShelahGuessing.pr_of_meeting aleph0_lt_aleph_one.le hk hm hc
  intro ρ hr lt
  have h : QuietThrough ρ := fun L le => quiet L (le.trans_lt lt)
  exact h.meeting hr le_rfl

theorem stationary_high_of_not_pr (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof)
    (fail : ¬ ShelahGuessing.Pr μ κ) :
    ∃ L < μ, L.IsSingular ∧ L.ord.cof = ℵ₁ ∧ IsStationary (highCountablePp L) := by
  by_contra! quiet
  exact fail (pr_of_nonstationary_pp quiet hk hm hc)

/-- At a singular aleph the index is a limit ordinal of the same
cofinality, hence its cardinality bounds that cofinality. -/
theorem aleph_omega_one_le_of_singular (hs : L.IsSingular) (hc : L.ord.cof = ℵ₁) :
    ℵ_ ((ℵ₁ : Cardinal.{u}).ord) ≤ L := by
  obtain ⟨α,rfl⟩ := mem_range_aleph_iff.mpr hs.aleph0_le
  rw [ord_aleph,Ordinal.cof_omega hs.isSuccLimit_of_aleph] at hc
  exact aleph_le_aleph.mpr (ord_le.mpr (hc.symm.trans_le (Ordinal.cof_le_card α)))

theorem stationary_high_of_not_pr_bounded (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof)
    (fail : ¬ ShelahGuessing.Pr μ κ) :
    ∃ L < μ, ℵ_ ((ℵ₁ : Cardinal.{u}).ord) ≤ L ∧ L.IsSingular ∧ L.ord.cof = ℵ₁ ∧
      IsStationary (highCountablePp L) := by
  obtain ⟨L,lt,hs,cf,sta⟩ := stationary_high_of_not_pr hk hm hc fail
  exact ⟨L,lt,aleph_omega_one_le_of_singular hs cf,hs,cf,sta⟩

theorem quietThrough_of_lt_aleph_omega_one (small : κ < ℵ_ ((ℵ₁ : Cardinal.{u}).ord)) :
    QuietThrough κ := by
  intro L le hs cf _
  exact small.not_ge ((aleph_omega_one_le_of_singular hs cf).trans le)

theorem meeting_of_lt_aleph_omega_one (hk : ℵ₁ ≤ κ)
    (small : κ < ℵ_ ((ℵ₁ : Cardinal.{u}).ord)) : ShelahGuessing.H ℵ₁ κ :=
  (quietThrough_of_lt_aleph_omega_one small).meeting hk le_rfl

/-- Guessing holds up to and including the first possible obstruction. -/
theorem pr_of_le_aleph_omega_one (hk : ℵ₁ < κ) (hm : κ < μ) (hc : ℵ₀ < κ.ord.cof)
    (small : μ ≤ ℵ_ ((ℵ₁ : Cardinal.{u}).ord)) : ShelahGuessing.Pr μ κ :=
  ShelahGuessing.pr_of_meeting aleph0_lt_aleph_one.le hk hm hc
    (fun _ hr lt => meeting_of_lt_aleph_omega_one hr (lt.trans_le small))

theorem pr_succ_of_lt_aleph_omega_one (hk : ℵ₁ < κ) (hc : ℵ₀ < κ.ord.cof)
    (small : κ < ℵ_ ((ℵ₁ : Cardinal.{u}).ord)) : ShelahGuessing.Pr (Order.succ κ) κ :=
  pr_of_le_aleph_omega_one hk (Order.lt_succ _) hc (Order.succ_le_of_lt small)

end InfinitaryCombinatorics.PCF
