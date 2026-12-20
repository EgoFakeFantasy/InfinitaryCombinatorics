import InfinitaryCombinatorics.PCF.FixedPointCovering
import InfinitaryCombinatorics.PCF.SmallIntervalPP

/-! # SSH detected by single blocks of uncountable size

At a singular base κ it suffices to cover at one uncountable size
between cf κ and κ. The successor of cf κ always works, also when
cf κ is countable. The converse uses the global fixed-point theorem.
All families, indices, and products here use the original universe.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {κ μ θ σ : Cardinal.{u}}

/-- The uncountable part of the single-block covering law. -/
def UncountableBlocks : Prop :=
  ∀ κ μ : Cardinal.{u}, ℵ₀ < μ → μ < κ → CoverBound (Point κ) μ μ 2 (Order.succ κ)

theorem pseudopower_of_blocks (hk : κ.IsSingular) (lo : κ.ord.cof ≤ μ) (hi : μ < κ)
    (cover : CoverBound (Point κ) μ μ 2 (Order.succ κ)) :
    pseudopower κ = Order.succ κ := by
  have bound := cover.ppAt_le hk le_rfl hi (mk_ord_toType κ).ge
  exact le_antisymm ((ppAt_mono hk le_rfl lo).trans bound) (ppAt_bounds hk le_rfl).1

theorem uncountableBlocks_iff : UncountableBlocks.{u} ↔ ShelahStrong.{u} := by
  constructor
  · intro covers κ hk
    have inf := (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le
    have lo := Order.lt_succ κ.ord.cof
    have hi := hk.isSuccLimit.succ_lt hk.cof_ord_lt
    exact pseudopower_of_blocks hk lo.le hi (covers κ _ (inf.trans_lt lo) hi)
  · intro ssh κ μ hμ hκ
    have bound := ssh.ssh_single_block (Y := Point κ) hμ.le (hκ.trans_eq (mk_ord_toType κ).symm)
    rwa [mk_ord_toType] at bound

/-- Full cardinal arithmetic below the base. This also retains the term
2^μ when the power set of μ is already large. -/
theorem ShelahStrong.power (ssh : ShelahStrong.{u}) (hμ : ℵ₀ ≤ μ) (hκ : μ < κ) :
    κ ^ μ = max (if κ.ord.cof ≤ μ then Order.succ κ else κ) (2 ^ μ) := by
  have lt := hκ.trans_eq (mk_ord_toType κ).symm
  have e := power_eq_cof_max hμ lt
  rw [ssh.ssh_inclusion_cof hμ lt, mk_ord_toType] at e
  exact e

/-- The singular cardinals hypothesis in its exponent form. -/
def SingularCardinalHypothesis : Prop :=
  ∀ κ : Cardinal.{u}, κ.IsSingular → 2 ^ κ.ord.cof < κ → κ ^ κ.ord.cof = Order.succ κ

theorem ShelahStrong.sch (ssh : ShelahStrong.{u}) : SingularCardinalHypothesis.{u} := by
  intro κ hk small
  have hi := (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le
  rw [ssh.power hi hk.cof_ord_lt, ite_eq_left le_rfl, max_eq_left (small.le.trans (Order.le_succ κ))]

theorem ShelahStrong.strongLimit (ssh : ShelahStrong.{u}) (hk : κ.IsSingular)
    (lim : κ.IsStrongLimit) : 2 ^ κ = Order.succ κ :=
  (singular_strong_limit_power hk lim).symm.trans (ssh.sch κ hk (lim.isStrongPrelimit hk.cof_ord_lt))

end InfinitaryCombinatorics.PCF
