import InfinitaryCombinatorics.MAD.PlateIntervals
import InfinitaryCombinatorics.MAD.PlateCuts
import InfinitaryCombinatorics.MAD.PlateLevels

/-!
# Reduction of the row principle to singular predecessors

Above ℵ_ω a regular predecessor has coherent lists. At a limit of
cofinality at most ℵ₁ use the cofinal overlay. At other limits the
countable covering formula provides the level construction. Below
ℵ_{ω₂} the latter case never arises.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal

private theorem first_big : ℵ₁ < ℵ_ (ω : Ordinal.{0}) :=
  aleph_lt_aleph.mpr Ordinal.one_lt_omega0

theorem singular_above_one {χ : Cardinal.{0}} (hs : χ.IsSingular) : ℵ₁ < χ :=
  first_big.trans_le hs.aleph_omega0_le

private theorem build_schedules (b : boundingNumber = ℵ₁)
    (large : ℵ_ ω ≤ R0.splittingNumber)
    (meet : ∀ μ, ℵ₁ ≤ μ → μ ≤ R0.splittingNumber → ShelahGuessing.H ℵ₁ μ)
    (limits : ∀ μ ≤ R0.splittingNumber, ℵ_ ω < μ → Order.IsSuccLimit μ →
      μ.ord.cof ≤ ℵ₁ ∨ CountableCoverFormula.{0})
    (localG : ∀ χ < R0.splittingNumber, χ.IsSingular → ShelahGuessing.G χ)
    (Y : Set SIndex) : Parallel Y := by
  suffices build : ∀ μ ≤ R0.splittingNumber, ∀ W : Set SIndex, #W = μ → Parallel W from
    build #Y ((mk_set_le Y).trans_eq (mk_ord_toType _)) Y rfl
  intro μ
  refine wellFounded_lt.induction (C := fun μ : Cardinal.{0} =>
    μ ≤ R0.splittingNumber → ∀ W : Set SIndex, #W = μ → Parallel W) μ ?_
  intro μ ih upper W size
  rcases le_or_gt μ (ℵ_ ω) with low | high
  · exact parallel_at_first_limit b large (size.trans_le low)
  have big := first_big.trans high
  have smaller (Z : Set SIndex) (lt : #Z < μ) : Parallel Z :=
    ih _ lt (lt.le.trans upper) Z rfl
  have tables := meet μ big.le upper
  apply parallel_of_initial_orders b (b.trans_lt big).le size tables smaller
  intro V ord
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit μ with bot | ⟨χ,eq⟩ | lim
  · exact (big.not_ge (bot big.le)).elim
  · subst eq
    have atLeast : ℵ₁ < χ := first_big.trans_le (Order.lt_succ_iff.mp high)
    have less := (Order.lt_succ χ).trans_le upper
    have guess : ShelahGuessing.G χ := by
      rcases isRegular_or_isSingular (aleph0_lt_aleph_one.trans atLeast).le with reg | sing
      · exact (ShelahGuessing.pr_of_regular reg atLeast (meet χ atLeast.le less.le)).to_G
      exact localG χ less sing
    exact ord.parallel_of_timed b (isRegular_succ (aleph0_lt_aleph_one.trans atLeast).le)
      big (timedG_succ.mpr guess) smaller
  rcases limits μ upper high lim with cf | formula
  · exact ord.parallel_of_small_cof b big cf tables smaller
  exact ord.parallel_of_limit b (b.trans_lt big) lim formula smaller

theorem hasP_of_singular_guesses (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (meet : ∀ μ, ℵ₁ ≤ μ → μ ≤ R0.splittingNumber → ShelahGuessing.H ℵ₁ μ)
    (limits : ∀ μ ≤ R0.splittingNumber, ℵ_ ω < μ → Order.IsSuccLimit μ →
      μ.ord.cof ≤ ℵ₁ ∨ CountableCoverFormula.{0})
    (localG : ∀ χ < R0.splittingNumber, χ.IsSingular → ShelahGuessing.G χ) : HasP := by
  rcases lt_or_ge R0.splittingNumber (ℵ_ ω) with lt | ge
  · exact meeting_below_aleph_omega (b.trans_lt high) lt
  exact parallel_to_P (b.trans_lt high) (build_schedules b ge meet limits localG univ)

private theorem limit_cof_below_second {μ : Cardinal.{0}} (high : ℵ_ ω < μ)
    (lim : Order.IsSuccLimit μ) (upper : μ < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) :
    μ.ord.cof ≤ ℵ₁ := by
  obtain ⟨α,rfl⟩ := mem_range_aleph_iff.mpr ((aleph0_le_aleph _).trans high.le)
  have index : Order.IsSuccLimit α := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨β,rfl⟩ | h
    · exact (Ordinal.omega0_pos.not_gt (aleph_lt_aleph.mp high)).elim
    · exact (lim.succ_ne (ℵ_ β) (succ_aleph β)).elim
    exact h
  rw [ord_aleph,Ordinal.cof_omega index]
  exact (Ordinal.cof_le_card _).trans (Order.lt_succ_iff.mp
    (lt_ord.mp (aleph_lt_aleph.mp upper)))

/-- No cardinal arithmetic assumption. Only meeting and guessing at
singular predecessors remain as inputs. -/
theorem hasP_iff_below_second_index (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) :
    HasP ↔
      (∀ μ, ℵ₁ ≤ μ → μ ≤ R0.splittingNumber → ShelahGuessing.H ℵ₁ μ) ∧
      (∀ χ < R0.splittingNumber, χ.IsSingular → ShelahGuessing.G χ) := by
  refine ⟨fun p => ⟨fun _ => p.lower_meeting b,fun χ lt hs =>
    (p.lower_pr b (singular_above_one hs).le lt).to_G⟩,?_⟩
  rintro ⟨meet,guess⟩
  exact hasP_of_singular_guesses b high meet
    (fun _ le big lim => Or.inl (limit_cof_below_second big lim (le.trans_lt upper))) guess

theorem singular_cof_below_first {χ : Cardinal.{0}} (hs : χ.IsSingular)
    (low : χ < ℵ_ ((ℵ₁ : Cardinal.{0}).ord)) : χ.ord.cof = ℵ₀ := by
  have big := (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le
  obtain ⟨α,rfl⟩ := mem_range_aleph_iff.mpr hs.aleph0_le
  refine le_antisymm ?_ big
  rw [ord_aleph,Ordinal.cof_omega hs.isSuccLimit_of_aleph]
  exact (Ordinal.cof_le_card _).trans (lt_aleph_one_iff.mp (lt_ord.mp (aleph_lt_aleph.mp low)))

/-- At the endpoint the sole remaining ordinary meeting hypothesis is
at the splitting number itself. -/
theorem hasP_iff_through_first_index (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber ≤ ℵ_ ((ℵ₁ : Cardinal.{0}).ord)) :
    HasP ↔ ShelahGuessing.H ℵ₁ R0.splittingNumber ∧
      ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → ShelahGuessing.G χ := by
  have bound := upper.trans_lt (aleph_lt_aleph.mpr (ord_lt_ord.mpr (Order.lt_succ _)))
  rw [hasP_iff_below_second_index b high bound]
  refine ⟨fun h => ⟨h.1 _ high.le le_rfl,fun _ lt hs _ => h.2 _ lt hs⟩,?_⟩
  rintro ⟨meet,guess⟩
  refine ⟨?_,fun χ lt hs => guess χ lt hs (singular_cof_below_first hs (lt.trans_le upper))⟩
  intro μ lo le
  rcases le.eq_or_lt with eq | lt
  · exact eq.symm ▸ meet
  exact meeting_of_lt_aleph_omega_one lo (lt.trans_le upper)

theorem hasP_iff_below_first_index (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber < ℵ_ ((ℵ₁ : Cardinal.{0}).ord)) :
    HasP ↔ ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ShelahGuessing.Pr (Order.succ χ) ℵ₁ := by
  refine ⟨fun p _ lt hs _ => p.lower_pr b (singular_above_one hs).le lt,fun h => ?_⟩
  exact (hasP_iff_through_first_index b high upper.le).mpr
    ⟨meeting_of_lt_aleph_omega_one high.le upper,fun χ lt hs cf => (h χ lt hs cf).to_G⟩

/-- No upper bound on 𝔰. The covering formula supplies the regular
and limit steps, but does not assert the local countable-cofinality
guesses on the right. -/
theorem hasP_iff_countable_formula (h : CountableCoverFormula.{0})
    (b : boundingNumber = ℵ₁) (high : ℵ₁ < R0.splittingNumber) :
    HasP ↔ ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ShelahGuessing.G χ := by
  refine ⟨fun p _ lt hs _ => (p.lower_pr b (singular_above_one hs).le lt).to_G,fun g => ?_⟩
  refine hasP_of_singular_guesses b high (fun _ lo _ => h.meeting lo)
    (fun _ _ _ _ => Or.inr h) ?_
  intro χ lt hs
  rcases (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le.eq_or_lt with eq | highcf
  · exact g χ lt hs eq.symm
  exact h.g_of_uncountable_cof highcf

theorem hasP_iff_ssh_pr (h : ShelahStrong.{0})
    (b : boundingNumber = ℵ₁) (high : ℵ₁ < R0.splittingNumber) :
    HasP ↔ ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ShelahGuessing.Pr (Order.succ χ) ℵ₁ := by
  refine ⟨fun p _ lt hs _ => p.lower_pr b (singular_above_one hs).le lt,fun g => ?_⟩
  exact (hasP_iff_countable_formula h.countable_formula b high).mpr
    (fun χ lt hs cf => (g χ lt hs cf).to_G)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
