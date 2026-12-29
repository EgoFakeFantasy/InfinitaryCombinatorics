import InfinitaryCombinatorics.PCF.TimedCovering

/-!
# The first obstruction to earlier inclusion-cofinal tables

At a base of uncountable cofinality, every countable subset belongs
to a proper initial segment. The first failure below a regular bound
therefore occurs at a singular of countable cofinality. In the case
of a countable aleph index, the small-interval representation theorem
also identifies the pseudopower there.
-/

namespace InfinitaryCombinatorics.PCF
open Set Cardinal Ordinal
universe u
variable {ν ρ : Cardinal.{u}}

theorem countableCof_lt_of_high_cof (reg : ν.IsRegular) (lt : ρ < ν)
    (cf : ℵ₀ < ρ.ord.cof)
    (small : ∀ μ < ρ, ℵ₀ < μ → countableCof μ < ν) : countableCof ρ < ν := by
  have big := cf.trans_le (Ordinal.cof_ord_le ρ)
  choose F num sizes hit using fun x : Point ρ =>
    countable_tables_on (big.trans lt) (Iio x) (small _ (initial_small x))
  let P := ⋃ x, F x
  have few : #P < ν :=
    (card_iUnion_lt_iff_forall_of_isRegular reg ((mk_ord_toType ρ).trans_lt lt)).mpr num
  have cov : CoverBound (Point ρ) ℵ₀ ℵ₀ 2 #P := by
    refine (cover_iff_blocks le_rfl (big.le.trans_eq (mk_ord_toType ρ).symm)).mpr
      ⟨P,le_rfl,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx⟩ := mem_iUnion.mp ht
      exact (sizes x t hx).2
    intro S cnt
    have bounded : ¬ IsCofinal S :=
      fun h => cf.not_ge ((Ordinal.cof_toType _).symm.trans_le ((Order.cof_le h).trans cnt))
    obtain ⟨x,hx⟩ := not_isCofinal_iff.mp bounded
    obtain ⟨t,ht,sub⟩ := hit x S (fun i hi => hx i hi) cnt
    exact ⟨t,mem_iUnion.mpr ⟨x,ht⟩,sub⟩
  exact ((countableCof_le_iff_cover big.le).mpr cov).trans_lt few

/-- The least bad cardinal is retained, including the bound on every
smaller uncountable base. -/
theorem first_countableCof_obstruction (reg : ν.IsRegular)
    (bad : ¬ ∀ ρ < ν, ℵ₀ < ρ → countableCof ρ < ν) :
    ∃ ρ < ν, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ ν ≤ countableCof ρ ∧
      ∀ μ < ρ, ℵ₀ < μ → countableCof μ < ν := by
  let T := {ρ : Cardinal.{u} | ρ < ν ∧ ℵ₀ < ρ ∧ ν ≤ countableCof ρ}
  have ne : T.Nonempty := by
    by_contra empty
    exact bad fun ρ lt big => lt_of_not_ge fun gap => empty ⟨ρ,lt,big,gap⟩
  obtain ⟨ρ,⟨lt,big,gap⟩,minimal⟩ := Cardinal.lt_wf.has_min T ne
  have below : ∀ μ < ρ, ℵ₀ < μ → countableCof μ < ν :=
    fun μ l h => lt_of_not_ge fun fail => minimal μ ⟨l.trans lt,h,fail⟩ l
  have ub : ρ.ord.cof ≤ ℵ₀ := le_of_not_gt fun high =>
    gap.not_gt (countableCof_lt_of_high_cof reg lt high below)
  have hs : ρ.IsSingular := ⟨big.le,(ub.trans_lt big).ne⟩
  exact ⟨ρ,lt,hs,ub.antisymm (isRegular_cof (isSuccLimit_ord big.le)).aleph0_le,gap,below⟩

theorem early_cofinal_tables_iff_singular (reg : ν.IsRegular) (high : ℵ₁ < ν) :
    EarlyCofinalTables ν ↔
      ∀ ρ < ν, ρ.IsSingular → ρ.ord.cof = ℵ₀ → countableCof ρ < ν := by
  rw [early_cofinal_tables_iff reg high]
  refine ⟨fun h ρ lt hs cf => h ρ lt (cf.symm.trans_lt hs.cof_ord_lt),?_⟩
  intro h
  by_contra bad
  obtain ⟨ρ,lt,hs,cf,gap,_⟩ := first_countableCof_obstruction reg bad
  exact gap.not_gt (h ρ lt hs cf)

theorem countableCof_obstruction_of_not_timedG (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    (fail : ¬ TimedG ν) :
    ∃ ρ < ν, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ ν ≤ countableCof ρ ∧
      ∀ μ < ρ, ℵ₀ < μ → countableCof μ < ν :=
  first_countableCof_obstruction reg fun h => fail (early_cofinal_tables reg hu h).timedG

/-- In a countable interval of aleph indices the actual cofinality is
a represented pseudopower. Minimality rules out every smaller base. -/
theorem countableCof_first_eq_pp (hs : ρ.IsSingular) (cf : ρ.ord.cof = ℵ₀)
    (gap : ν ≤ countableCof ρ) (below : ∀ μ < ρ, ℵ₀ < μ → countableCof μ < ν)
    {α : Ordinal.{u}} (index : ℵ_ α = ρ) (cnt : α.card ≤ ℵ₀) :
    countableCof ρ = pseudopower ρ := by
  have big := cf.symm.trans_lt hs.cof_ord_lt
  have eq := mk_ord_toType ρ
  obtain ⟨_,_,hi,hr,ha,hb,hall⟩ := aleph_interval hs index le_rfl cnt
  obtain ⟨μ,hμ,lo,le,_,_,pp⟩ := fixedSets_cof_representation (X := Point ρ) le_rfl
    (by rw [Point,mk_ord_toType]; exact hs) (big.trans_eq eq.symm) hr hi ha
    (fun i => (hb i).trans_eq eq.symm) (fun τ hτ u => hall τ hτ (u.trans_eq eq))
  change ppAt μ ℵ₀ = countableCof ρ at pp
  rcases (le.trans_eq eq).eq_or_lt with rfl | lt
  · unfold pseudopower
    rw [cf]
    exact pp.symm
  have low : ppAt μ ℵ₀ ≤ countableCof μ :=
    ppAt_le_fixedSets_cof le_rfl hμ lo (mk_ord_toType μ).ge
  exact ((gap.trans (pp.symm.trans_le low)).not_gt (below μ lt lo)).elim

theorem pp_obstruction_of_not_early_tables (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    (bound : ν ≤ ℵ_ (ℵ₁ : Cardinal.{u}).ord) (fail : ¬ EarlyCofinalTables ν) :
    ∃ ρ < ν, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ ν ≤ pseudopower ρ := by
  obtain ⟨ρ,lt,hs,cf,gap,below⟩ := first_countableCof_obstruction reg
    (fun h => fail (early_cofinal_tables reg hu h))
  obtain ⟨α,hα⟩ := mem_range_aleph_iff.mpr hs.aleph0_le
  have cnt : α.card ≤ ℵ₀ := lt_aleph_one_iff.mp
    (lt_ord.mp (aleph_lt_aleph.mp (hα.trans_lt (lt.trans_le bound))))
  exact ⟨ρ,lt,hs,cf,gap.trans_eq (countableCof_first_eq_pp hs cf gap below hα cnt)⟩

theorem pp_obstruction_of_not_timedG (reg : ν.IsRegular) (hu : ℵ₀ < ν)
    (bound : ν ≤ ℵ_ (ℵ₁ : Cardinal.{u}).ord) (fail : ¬ TimedG ν) :
    ∃ ρ < ν, ρ.IsSingular ∧ ρ.ord.cof = ℵ₀ ∧ ν ≤ pseudopower ρ :=
  pp_obstruction_of_not_early_tables reg hu bound (fun h => fail h.timedG)

/-- Within this range the strict local bound can equivalently be
tested on ordinary pseudopowers at countable cofinality. -/
theorem early_cofinal_tables_iff_low_pp (reg : ν.IsRegular) (high : ℵ₁ < ν)
    (bound : ν ≤ ℵ_ (ℵ₁ : Cardinal.{u}).ord) :
    EarlyCofinalTables ν ↔
      ∀ ρ < ν, ρ.IsSingular → ρ.ord.cof = ℵ₀ → pseudopower ρ < ν := by
  constructor
  · intro h ρ lt hs cf
    have big := cf.symm.trans_lt hs.cof_ord_lt
    unfold pseudopower
    rw [cf]
    exact (ppAt_le_fixedSets_cof le_rfl hs big (mk_ord_toType ρ).ge).trans_lt
      (h.bound reg high lt big)
  intro good
  by_contra fail
  obtain ⟨ρ,lt,hs,cf,gap⟩ := pp_obstruction_of_not_early_tables reg
    (aleph0_lt_aleph_one.trans high) bound fail
  exact gap.not_gt (good ρ lt hs cf)

end InfinitaryCombinatorics.PCF
