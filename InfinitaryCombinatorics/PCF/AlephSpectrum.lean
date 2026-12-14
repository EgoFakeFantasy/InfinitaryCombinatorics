import InfinitaryCombinatorics.PCF.SmallIntervalPP
import InfinitaryCombinatorics.PCF.BoundedRepresentation

/-!
# The pseudopower spectrum at a strong limit away from aleph fixed points

Apply the one-block covering theorem to the successors enumerated by
the aleph index, then localize and use no holes. The endpoint is
represented, also in countable cofinality; only the final assertion
about the bounded ideal requires uncountable cofinality.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ μ τ : Cardinal.{u}}

/-- Supply the regular interval, rather than requiring an enumeration
as an extra hypothesis. -/
theorem aleph_interval {α : Ordinal.{u}} (hm : μ.IsSingular) (he : ℵ_ α = μ)
    (hk : ℵ₀ ≤ κ) (hidx : α.card ≤ κ) :
    ∃ (S : Set α.ToType) (a : S → Cardinal.{u}), #S ≤ κ ∧
      (∀ i, (a i).IsRegular) ∧ (∀ i, κ < a i) ∧ (∀ i, a i < μ) ∧
      ∀ ν, Order.succ κ ≤ ν → ν < μ → Order.succ ν ∈ range a := by
  let b (i : α.ToType) := ℵ_ (Ordinal.ToType.mk.symm i).val
  let S := {i | κ ≤ b i}
  refine ⟨S,fun i => Order.succ (b i.val),(mk_set_le S).trans ((mk_toType _).trans_le hidx),
    fun i => isRegular_succ (hk.trans i.property),
    fun i => i.property.trans_lt (Order.lt_succ _),fun i => ?_,fun ν hν hu => ?_⟩
  · exact hm.isSuccLimit.succ_lt ((aleph_lt_aleph.mpr
      (Ordinal.ToType.mk.symm i.val).property).trans_eq he)
  obtain ⟨β,hβ⟩ := mem_range_aleph_iff.mpr (hk.trans (Order.succ_le_iff.mp hν).le)
  let i := Ordinal.ToType.mk (o := α) ⟨β,aleph_lt_aleph.mp (hβ.trans_lt (hu.trans_eq he.symm))⟩
  have hb : b i = ν := by simp [b,i,hβ]
  exact ⟨⟨i,(Order.succ_le_iff.mp hν).le.trans_eq hb.symm⟩,congrArg Order.succ hb⟩

/-- In the nonfixed case, one can always take a large enough exponent
strictly smaller than μ, even if the original exponent is cf μ. -/
theorem aleph_exponent (hm : μ.IsSingular) (hf : μ < ℵ_ μ.ord) :
    ∃ (α : Ordinal.{u}) (θ : Cardinal.{u}), ℵ_ α = μ ∧ ℵ₀ ≤ θ ∧ α.card ≤ θ ∧ θ < μ := by
  obtain ⟨α,he⟩ := mem_range_aleph_iff.mpr hm.1
  have h₀ := hm.1.lt_of_ne (fun h => not_isSingular_aleph0 (h.symm ▸ hm))
  exact ⟨α,max ℵ₀ α.card,he,le_max_left _ _,le_max_right _ _,
    max_lt h₀ (lt_ord.mp (aleph_lt_aleph.mp (he.trans_lt hf)))⟩

/-- Off the fixed points of aleph the strong-limit endpoint is attained
at the least possible number of coordinates. -/
theorem strong_limit_endpoint (hm : μ.IsSingular) (hl : μ.IsStrongLimit)
    (hf : μ < ℵ_ μ.ord) :
    Represented μ μ.ord.cof (2 ^ μ) ∧ pseudopower μ = 2 ^ μ := by
  suffices ∀ (X : Type u), #X = μ →
      Represented μ μ.ord.cof (2 ^ μ) ∧ pseudopower μ = 2 ^ μ from
    this (Point μ) (mk_ord_toType μ)
  intro X hX
  subst μ
  obtain ⟨_,_,he,hk,hidx,ht⟩ := aleph_exponent hm hf
  obtain ⟨_,_,hi,hr,ha,hb,hall⟩ := aleph_interval hm he hk hidx
  exact small_interval_pp_strong_limit hk hm hl ht hr hi ha hb hall

theorem ppAt_strong_limit (hm : μ.IsSingular) (hl : μ.IsStrongLimit)
    (hf : μ < ℵ_ μ.ord) (hc : μ.ord.cof ≤ κ) (hk : κ < μ) : ppAt μ κ = 2 ^ μ := by
  apply le_antisymm
  · exact (ppAt_bounds hm hc).2.trans ((power_le_power_left hm.pos.ne' hk.le).trans_eq
      (power_self_eq hm.1))
  · exact (strong_limit_endpoint hm hl hf).2.symm.trans_le (ppAt_mono hm le_rfl hc)

/-- The full regular spectrum, including the top. No bounded-ideal
hypothesis is imposed on these representations. -/
theorem represented_strong_limit_iff (hm : μ.IsSingular) (hl : μ.IsStrongLimit)
    (hf : μ < ℵ_ μ.ord) (hc : μ.ord.cof ≤ κ) (hk : κ < μ) :
    Represented μ κ τ ↔ τ.IsRegular ∧ μ < τ ∧ τ ≤ 2 ^ μ := by
  constructor
  · intro h
    exact ⟨h.1,Order.succ_le_iff.mp h.bounds.1,
      h.bounds.2.trans ((power_le_power_left hm.pos.ne' hk.le).trans_eq (power_self_eq hm.1))⟩
  rintro ⟨hr,hlt,hu⟩
  have h := (strong_limit_endpoint hm hl hf).1.no_holes hm hm.cof_ord_lt hr hlt hu
  exact (((gammaRepresentable_aleph0_iff hm hm.cof_ord_lt).mpr h).mono
    (Order.succ_le_succ hc) le_rfl).represented

/-- At uncountable cofinality one may use the bounded ideal on cf μ. -/
theorem bounded_strong_limit (hm : μ.IsSingular) (hl : μ.IsStrongLimit)
    (hf : μ < ℵ_ μ.ord) (hω : ℵ₀ < μ.ord.cof) (hr : τ.IsRegular)
    (hlt : μ < τ) (hu : τ ≤ 2 ^ μ) : ∃ c, BoundedRepresentation μ τ c := by
  have hw := (represented_strong_limit_iff hm hl hf le_rfl hm.cof_ord_lt).mpr ⟨hr,hlt,hu⟩
  exact hw.by_bounded hm hω le_rfl hm.cof_ord_lt ⟨_,hm.cof_ord_lt,fun _ _ hn hν hc =>
    (ppAt_bounds hν hc).2.trans_lt (power_lt_limit hl hn hm.cof_ord_lt)⟩

/-- In particular the endpoint at ℵ_ω has a countable representation.
This does not assert that its ideal is Fin. -/
theorem aleph_omega_spectrum (hl : (ℵ_ Ordinal.omega0.{u}).IsStrongLimit) :
    Represented (ℵ_ Ordinal.omega0) ℵ₀ τ ↔
      τ.IsRegular ∧ ℵ_ Ordinal.omega0 < τ ∧ τ ≤ 2 ^ (ℵ_ Ordinal.omega0) := by
  apply represented_strong_limit_iff isSingular_aleph_omega0 hl
  · exact aleph_lt_aleph.mpr (lt_ord.mpr (by simp))
  · simp
  · simp

end InfinitaryCombinatorics.PCF
