import InfinitaryCombinatorics.PCF.BlockCalculus
import InfinitaryCombinatorics.PCF.AlephCover

/-!
# Reduction to aleph fixed points of countable cofinality

Shelah, Sh:420 §6, Theorem 6.3(1). We prove the reduction in both
directions, with an arbitrary upper endpoint. We do not infer the
missing fixed-point calculation from its value at smaller cardinals.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X : Type u} {κ μ M : Cardinal.{u}}

/-- The remaining test at a singular aleph fixed point asks for
one countable block, not countably many. -/
def FixedPointCovers (M : Cardinal.{u}) : Prop :=
  ∀ μ ≤ M, ℵ₀ < μ → μ.ord.cof = ℵ₀ → ℵ_ μ.ord = μ →
    CoverBound (Point μ) ℵ₀ ℵ₀ 2 (Order.succ μ)

theorem FixedPointCovers.mono (h : FixedPointCovers M) (hle : μ ≤ M) :
    FixedPointCovers μ :=
  fun ν hv => h ν (hv.trans hle)

namespace ShelahStrong
variable (h : ShelahStrong.{u})
include h

/-- At a base of countable cofinality which is not fixed by aleph,
first use the larger block size given by the index, then shrink
inside the blocks. Only lower bases are used for this refinement. -/
theorem countable_cover (hx : ℵ₀ < #X) (hf : FixedPointCovers #X) :
    CoverBound X ℵ₀ ℵ₀ 2 (Order.succ #X) := by
  suffices ∀ μ : Cardinal.{u}, ∀ Y : Type u, #Y = μ → ℵ₀ < #Y →
      FixedPointCovers #Y → CoverBound Y ℵ₀ ℵ₀ 2 (Order.succ #Y) from
    this _ X rfl hx hf
  intro μ
  induction μ using Cardinal.lt_wf.induction with
  | ind μ ih =>
    intro Y he hy hfix
    have below {Z : Type u} (hl : ℵ₀ < #Z) (hu : #Z < #Y) :
        CoverBound Z ℵ₀ ℵ₀ 2 #Y :=
      (ih _ (hu.trans_eq he) Z rfl hl (hfix.mono hu.le)).enlarge (Order.succ_le_iff.mpr hu)
    rcases lt_or_ge ℵ₀ (#Y).ord.cof with hc | hc
    · exact (cover_of_high_cof le_rfl hc le_rfl (fun _ => below)).enlarge (Order.le_succ _)
    have hs : (#Y).IsSingular := ⟨hy.le,(hc.trans_lt hy).ne⟩
    have hc' := hc.antisymm (isRegular_cof (isSuccLimit_ord hy.le)).aleph0_le
    rcases (le_aleph_ord #Y).eq_or_lt with hfix' | hidx
    · exact (hfix _ le_rfl hy hc' hfix'.symm).pullback (mk_ord_toType _).ge
    obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hy.le
    have hlt := lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt hidx))
    let θ := max ℵ₀ α.card
    have ht : θ < #Y := max_lt hy hlt
    have hk : ℵ₀ ≤ θ := le_max_left _ _
    obtain ⟨_,_,hi,hr,ha,hb,hall⟩ := aleph_interval hs hα hk (le_max_right _ _)
    have hl := h.small_interval hk hs ht hr hi ha hb hall
    rw [fixedSets_cof hk ht.le] at hl
    have hcov : CoverBound Y θ θ 2 (Order.succ #Y) := by
      rw [← hl]
      exact (covSize_spec le_rfl one_lt_two).1
    exact hcov.shrink le_rfl hk ht.le (hy.le.trans (Order.le_succ _)) (fun _ hlo hhi =>
      (below hlo (hhi.trans_lt ht)).enlarge (Order.le_succ _))

/-- Every infinite block size reduces to the countable case using
the uncountable-multiplicity theorem. -/
theorem single_block_cover (hk : ℵ₀ ≤ κ) (hx : κ < #X) (hf : FixedPointCovers #X) :
    CoverBound X κ κ 2 (Order.succ #X) := by
  have hp : CoverBound X κ κ ℵ₁ (Order.succ #X) :=
    h.cover hk le_rfl hx isRegular_aleph_one aleph0_lt_aleph_one (Order.le_succ _)
      (fun _ _ => le_rfl)
  exact hp.bundle_countable hk hx.le (h.countable_cover (hk.trans_lt hx) hf)

theorem inclusion_cof (hk : ℵ₀ ≤ κ) (hx : κ < #X) (hf : FixedPointCovers #X) :
    Order.cof (FixedSets X κ) =
      if (#X).ord.cof ≤ κ then Order.succ #X else #X := by
  split
  next hc =>
    refine le_antisymm ?_ (Order.succ_le_iff.mpr (fixedSets_cof_jump hk hx hc))
    rw [fixedSets_cof hk hx.le]
    exact (covSize_spec le_rfl one_lt_two).2 (h.single_block_cover hk hx hf)
  next hc =>
    refine le_antisymm ?_ (fixedSets_cof_base hk hx)
    rw [fixedSets_cof hk hx.le]
    apply (covSize_spec le_rfl one_lt_two).2
    refine cover_of_high_cof hk (lt_of_not_ge hc) le_rfl ?_
    intro C hlo hhi
    exact (h.single_block_cover hk hlo (hf.mono hhi.le)).enlarge (Order.succ_le_iff.mpr hhi)

/-- Exact reduction of the bounded fragment of the covering theorem.
In the converse the only test exponent is countable. -/
theorem fixed_reduction :
    FixedPointCovers M ↔ ∀ (Y : Type u) (ρ : Cardinal.{u}), ℵ₀ ≤ ρ → ρ < #Y →
      #Y ≤ M → Order.cof (FixedSets Y ρ) =
        if (#Y).ord.cof ≤ ρ then Order.succ #Y else #Y := by
  constructor
  · exact fun hf _ _ hk hx hle => h.inclusion_cof hk hx (hf.mono hle)
  intro he ν hu hv hc _
  have hn : #(Point ν) = ν := mk_ord_toType _
  have hl := hv.trans_eq hn.symm
  have ha := he (Point ν) ℵ₀ le_rfl hl (hn.trans_le hu)
  rw [fixedSets_cof le_rfl hl.le,hn,hc,if_pos le_rfl] at ha
  rw [← ha]
  exact (covSize_spec le_rfl one_lt_two).1

/-- In particular no extra test is required below the first fixed point. -/
theorem below_first_fixed (hk : ℵ₀ ≤ κ) (hx : κ < #X)
    (hb : (#X).ord < Ordinal.nfp (fun α => (ℵ_ α).ord) 0) :
    Order.cof (FixedSets X κ) =
      if (#X).ord.cof ≤ κ then Order.succ #X else #X := by
  refine h.inclusion_cof hk hx ?_
  intro ν hν _ _ he
  exfalso
  apply hb.not_ge
  have hm : Monotone (fun α : Ordinal.{u} => (ℵ_ α).ord) :=
    fun _ _ h' => ord_le_ord.mpr (aleph_le_aleph.mpr h')
  exact (Ordinal.nfp_le_fp hm (show 0 ≤ ν.ord from bot_le) (ord_le_ord.mpr he.le)).trans
    (ord_le_ord.mpr hν)

end ShelahStrong

end InfinitaryCombinatorics.PCF
