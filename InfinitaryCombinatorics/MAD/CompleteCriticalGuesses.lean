import InfinitaryCombinatorics.MAD.CriticalPlate

/-!
# Completely separable extensions from the critical local estimates

The countable-cofinality guesses and the top endpoint only enter
when 𝔟 is ℵ₁. For larger 𝔟 one needs just ordinary meeting on the
smaller singulars of cofinality ℵ₁ with a lower covering gap.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal PCF Invariants
open ShelahGuessing (G H W)
variable {B : Set (Set ℕ)}

/-- This case has no upper bound on the splitting number. -/
theorem extension_of_critical_meeting (b : ℵ₁ < boundingNumber)
    (meet : ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ →
      LowerCoverGap χ → H ℵ₁ χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine extension_of_meeting b ?_ hb hc
  intro μ lo lt
  exact meeting_of_critical_points (b.le.trans lo) (fun χ le => meet χ (le.trans_lt lt))

/-- G is needed at the lower exceptional predecessors. At the endpoint
only H is required, and only when 𝔟 is ℵ₁. -/
theorem extension_of_critical_guesses
    (upper : boundingNumber = ℵ₁ →
      R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord))
    (endpoint : almostDisjointnessNumber < R0.splittingNumber → boundingNumber = ℵ₁ →
      R0.splittingNumber.ord.cof = ℵ₁ → LowerCoverGap R0.splittingNumber →
      H ℵ₁ R0.splittingNumber)
    (count : almostDisjointnessNumber < R0.splittingNumber → boundingNumber = ℵ₁ →
      ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → G χ)
    (uncount : almostDisjointnessNumber < R0.splittingNumber →
      ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ → LowerCoverGap χ → G χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine complete_under_P (fun gap => ?_) hb hc
  have high := boundingNumber_le_almostDisjointnessNumber.trans_lt gap
  rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | big
  · refine (hasP_iff_critical_guesses eq.symm (eq.trans_lt high) (upper eq.symm)).mpr
      ⟨endpoint gap eq.symm,?_⟩
    intro χ lt hs alt
    exact alt.elim (count gap eq.symm χ lt hs) fun h => uncount gap χ lt hs h.1 h.2
  refine hasP_of_meeting big high ?_
  intro μ lo lt
  refine meeting_of_critical_points (big.le.trans lo) ?_
  intro χ le hs cf jump
  exact (uncount gap χ (le.trans_lt lt) hs cf jump).meeting (singular_above_one hs).le

/-- The lower bounds test only pairs of singular cardinals with
cofinalities ω and ω₁. They allow countable covering at the lower
base to exceed its successor, up to the height of the upper one. -/
theorem extension_of_no_lower_gaps
    (upper : boundingNumber = ℵ₁ →
      R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord))
    (bounds : ∀ χ ≤ R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ →
      ∀ ρ < χ, ρ.IsSingular → ρ.ord.cof = ℵ₀ → countableCof ρ ≤ χ)
    (count : almostDisjointnessNumber < R0.splittingNumber → boundingNumber = ℵ₁ →
      ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → G χ ∨ W χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  have ok : ∀ χ ≤ R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₁ →
      ¬ LowerCoverGap χ := by
    rintro χ le hs cf ⟨ρ,lt,sing,co,jump⟩
    exact jump.not_ge (bounds χ le hs cf ρ lt sing co)
  rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | big
  · refine complete_under_P (fun gap => ?_) hb hc
    have high := eq.trans_lt (boundingNumber_le_almostDisjointnessNumber.trans_lt gap)
    apply (hasP_iff_of_no_lower_gaps eq.symm high (upper eq.symm) ok).mpr
    intro χ lt hs cf
    rcases count gap eq.symm χ lt hs cf with g | w
    · exact g
    have ge := (singular_above_one hs).le
    exact w.to_G ge (meeting_of_critical_points ge fun ρ le s c j =>
      (ok ρ (le.trans lt.le) s c j).elim)
  exact extension_of_critical_meeting big
    (fun χ lt hs cf j => (ok χ lt.le hs cf j).elim) hb hc

end InfinitaryCombinatorics.MADTheory.ShelahPlate
