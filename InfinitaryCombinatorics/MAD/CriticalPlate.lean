import InfinitaryCombinatorics.MAD.SingularPlate
import InfinitaryCombinatorics.PCF.MeetingCofinality

/-!
# The critical singular cardinals below the second uncountable index

At each smaller singular predecessor, local guessing supplies its own
meeting family. At cofinality ℵ₁ only points with a lower covering gap
need to be tested. At the top endpoint the necessary test is just H.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Cardinal PCF Invariants
open ShelahGuessing (G H Pr)
variable {χ : Cardinal.{0}}

theorem singular_cof_below_second (hs : χ.IsSingular)
    (low : χ < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) :
    χ.ord.cof = ℵ₀ ∨ χ.ord.cof = ℵ₁ := by
  rcases (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le.eq_or_lt with eq | high
  · exact Or.inl eq.symm
  refine Or.inr (le_antisymm ?_ (aleph_one_le_iff.mpr high))
  obtain ⟨α,rfl⟩ := mem_range_aleph_iff.mpr hs.aleph0_le
  rw [ord_aleph,Ordinal.cof_omega hs.isSuccLimit_of_aleph]
  exact (Ordinal.cof_le_card _).trans (Order.lt_succ_iff.mp (lt_ord.mp (aleph_lt_aleph.mp low)))

/-- At the smaller singular cardinals of uncountable cofinality
the only remaining cases have a strict jump from a smaller base. -/
theorem critical_of_not_g (hs : χ.IsSingular)
    (low : χ < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) (miss : ¬ G χ) :
    χ.ord.cof = ℵ₀ ∨ (χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ) := by
  rcases singular_cof_below_second hs low with eq | eq
  · exact Or.inl eq
  refine Or.inr ⟨eq,?_⟩
  by_contra no
  exact miss (g_of_no_lower_gap (aleph0_lt_aleph_one.trans_eq eq.symm) no)

theorem hasP_iff_critical_guesses (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) :
    HasP ↔
      (R0.splittingNumber.ord.cof = ℵ₁ → LowerCoverGap R0.splittingNumber →
        H ℵ₁ R0.splittingNumber) ∧
      ∀ χ < R0.splittingNumber, χ.IsSingular →
        (χ.ord.cof = ℵ₀ ∨ (χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ)) → G χ := by
  refine ⟨fun p => ⟨fun _ _ => p.lower_meeting b high.le le_rfl,
    fun _ lt hs _ => (p.lower_pr b (singular_above_one hs).le lt).to_G⟩,?_⟩
  rintro ⟨top,tests⟩
  apply (hasP_iff_below_second_index b high upper).mpr
  constructor
  · intro μ lo le
    refine meeting_of_critical_points lo ?_
    intro χ sub hs cf gap
    rcases (sub.trans le).eq_or_lt with eq | lt
    · subst χ
      exact top cf gap
    exact (tests χ lt hs (Or.inr ⟨cf,gap⟩)).meeting (singular_above_one hs).le
  intro χ lt hs
  by_contra no
  exact no (tests χ lt hs (critical_of_not_g hs (lt.trans upper) no))

theorem hasP_iff_critical_pr (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord)) :
    HasP ↔
      (R0.splittingNumber.ord.cof = ℵ₁ → LowerCoverGap R0.splittingNumber →
        H ℵ₁ R0.splittingNumber) ∧
      ∀ χ < R0.splittingNumber, χ.IsSingular →
        (χ.ord.cof = ℵ₀ ∨ (χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ)) →
        Pr (Order.succ χ) ℵ₁ := by
  refine ⟨fun p => ⟨fun _ _ => p.lower_meeting b high.le le_rfl,
    fun _ lt hs _ => p.lower_pr b (singular_above_one hs).le lt⟩,?_⟩
  rintro ⟨top,tests⟩
  exact (hasP_iff_critical_guesses b high upper).mpr
    ⟨top,fun χ lt hs need => (tests χ lt hs need).to_G⟩

/-- The local covering bounds are only imposed at singular heights
of cofinality ℵ₁, with no global covering formula. -/
theorem hasP_iff_of_no_lower_gaps (b : boundingNumber = ℵ₁)
    (high : ℵ₁ < R0.splittingNumber)
    (upper : R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord))
    (ok : ∀ χ ≤ R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ → ¬ LowerCoverGap χ) :
    HasP ↔ ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → G χ := by
  rw [hasP_iff_critical_guesses b high upper]
  refine ⟨fun h χ lt hs cf => h.2 χ lt hs (Or.inl cf),?_⟩
  intro tests
  refine ⟨fun cf gap => ?_,?_⟩
  · have hs : R0.splittingNumber.IsSingular :=
      ⟨(aleph0_lt_aleph_one.trans high).le,(cf.trans_lt high).ne⟩
    exact (ok _ le_rfl hs cf gap).elim
  intro χ lt hs alt
  exact alt.elim (tests χ lt hs) (fun h => (ok _ lt.le hs h.1 h.2).elim)

end InfinitaryCombinatorics.MADTheory.ShelahPlate
