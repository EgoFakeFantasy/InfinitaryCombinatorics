import InfinitaryCombinatorics.MAD.SingularPlate

/-!
# Completely separable extensions from local singular guesses

There are two ranges. Below ℵ_{ω₁} the ordinary meeting estimates are
theorems. The countable covering formula gives them with no bound on
the splitting number. In both ranges the remaining guesses are needed
only when 𝔟 = ℵ₁ and 𝔞 < 𝔰.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open ShelahGuessing (Level)
open scoped Ordinal
variable {B : Set (Set ℕ)}

theorem extension_of_singular_guesses
    (scope : R0.splittingNumber < ℵ_ ((ℵ₁ : Cardinal.{0}).ord) ∨ CountableCoverFormula.{0})
    (guesses : almostDisjointnessNumber < R0.splittingNumber → boundingNumber = ℵ₁ →
      ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ → ShelahGuessing.G χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | big
  · refine complete_under_P (fun gap => ?_) hb hc
    have high := eq.trans_lt (boundingNumber_le_almostDisjointnessNumber.trans_lt gap)
    rcases scope with bound | h
    · exact (hasP_iff_through_first_index eq.symm high bound.le).mpr
        ⟨meeting_of_lt_aleph_omega_one high.le bound,guesses gap eq.symm⟩
    exact (hasP_iff_countable_formula h eq.symm high).mpr (guesses gap eq.symm)
  rcases scope with bound | h
  · exact extension_of_splitting_le_aleph_omega_one big bound.le hb hc
  exact extension_of_countable_formula h big hb hc

/-- Below the second uncountable index the local pseudopower condition
is used only for the ordinary meeting families. -/
theorem extension_of_quiet_singular_guesses
    (bound : R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord))
    (quiet : QuietThrough R0.splittingNumber)
    (guesses : almostDisjointnessNumber < R0.splittingNumber → boundingNumber = ℵ₁ →
      ∀ χ < R0.splittingNumber, χ.IsSingular → ShelahGuessing.G χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | big
  · refine complete_under_P (fun gap => ?_) hb hc
    have high := eq.trans_lt (boundingNumber_le_almostDisjointnessNumber.trans_lt gap)
    exact (hasP_iff_below_second_index eq.symm high bound).mpr
      ⟨fun _ lo le => quiet.meeting lo le,guesses gap eq.symm⟩
  exact extension_of_meeting big
    (fun _ lo lt => quiet.meeting (big.le.trans lo) lt.le) hb hc

/-- Failure of W prevents every diagonal cover by sets in the
approachability ideal. The stationary remainder may depend on the cover. -/
theorem stationary_outside_approachability {χ : Cardinal.{0}} (inf : ℵ₀ ≤ χ)
    (fail : ¬ ShelahGuessing.W χ) (F : Level χ → Set (Level χ))
    (small : ∀ i, ApproachabilitySmall (F i)) :
    IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ∀ i < γ, γ ∉ F i} := by
  have reg := isRegular_succ inf
  have hu := inf.trans_lt (Order.lt_succ χ)
  let := Cardinal.noMaxOrder reg.aleph0_le
  have : Infinite (Level χ) := aleph0_le_mk_iff.mp (hu.le.trans_eq (mk_ord_toType _).symm)
  have cf : Order.cof (Level χ) = Order.succ χ := (Ordinal.cof_toType _).trans reg.cof_ord
  have hi (x : Level χ) : #(Iic x) < Order.cof (Level χ) :=
    Cardinal.lift_lt.mp (PcfProject.smallInitialSegments_ord_toType_of_isRegular reg x)
  obtain ⟨P,size,C,club,read⟩ := approachability_diagonal (hu.trans_eq cf.symm) hi F small
  by_contra miss
  obtain ⟨D,hD,bad⟩ := not_isStationary_iff.mp miss
  apply fail
  apply weak_of_approachabilitySmall inf
  refine ⟨P,size,C ∩ D,club.inter (ShelahGuessing.level_cof inf) hD,?_⟩
  intro γ hγ co
  apply read γ hγ.1
  by_contra none
  exact Set.disjoint_left.mp bad ⟨co,fun i lt hit => none ⟨i,lt,hit⟩⟩ hγ.2

/-- Choose a different earlier member of the approachability ideal
at each cut. No common sequence or club across different χ is needed. -/
theorem extension_of_singular_diagonal
    (scope : R0.splittingNumber < ℵ_ ((ℵ₁ : Cardinal.{0}).ord) ∨ CountableCoverFormula.{0})
    (covers : ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ∃ (F : Level χ → Set (Level χ)) (C : Set (Level χ)), (∀ i, ApproachabilitySmall (F i)) ∧
        IsClub C ∧ ∀ γ ∈ C, Order.cof (Iio γ) = ℵ₁ → ∃ i < γ, γ ∈ F i)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine extension_of_singular_guesses scope ?_ hb hc
  intro _ _ χ lt hs cf
  have big := (singular_above_one hs).le
  have meet : ShelahGuessing.H ℵ₁ χ := scope.elim
    (fun h => meeting_of_lt_aleph_omega_one big (lt.trans h)) (fun h => h.meeting big)
  suffices w : ShelahGuessing.W χ from w.to_G big meet
  by_contra miss
  obtain ⟨F,C,small,club,read⟩ := covers χ lt hs cf
  obtain ⟨γ,hγ,hC⟩ := stationary_outside_approachability hs.aleph0_le miss F small club
  obtain ⟨i,hi,mem⟩ := read γ hC hγ.1
  exact hγ.2 i hi mem

theorem extension_of_ssh_lists (h : ShelahStrong.{0})
    (lists : ∀ χ < R0.splittingNumber, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ShelahGuessing.CoherentLists χ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine extension_of_singular_guesses (Or.inr h.countable_formula) ?_ hb hc
  intro _ _ χ lt hs cf
  have big := (singular_above_one hs).le
  exact ((lists χ lt hs cf).pr big (h.meeting big)).to_G

/-- The first bad singular predecessor is common to all the negative
conclusions. In the formula case the obstruction also rules out every
diagonal list of narrow approximation schemes at that same successor. -/
theorem first_singular_extension_obstruction
    (scope : R0.splittingNumber < ℵ_ ((ℵ₁ : Cardinal.{0}).ord) ∨ CountableCoverFormula.{0})
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    boundingNumber = ℵ₁ ∧ almostDisjointnessNumber < R0.splittingNumber ∧ ¬ HasP ∧
      ∃ χ < R0.splittingNumber, χ.IsSingular ∧ χ.ord.cof = ℵ₀ ∧
        (∀ ρ < χ, ρ.IsSingular → ρ.ord.cof = ℵ₀ → ShelahGuessing.Pr (Order.succ ρ) ℵ₁) ∧
        ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁ ∧ ¬ ShelahGuessing.G χ ∧
        ¬ ShelahGuessing.W χ ∧ ¬ ShelahGuessing.CoherentLists χ ∧ ¬ WeakSquare χ ∧
        (∀ F : Level χ → Set (Level χ), (∀ i, ApproachabilitySmall (F i)) →
          IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ∀ i < γ, γ ∉ F i}) ∧
        (CountableCoverFormula.{0} →
          ∀ F : Level χ → Level χ → Level χ → Set (Level χ), (∀ i, NarrowSlices (F i)) →
          IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧
            ∀ i < γ, ¬ EarlyApproximation (F i) γ}) := by
  have b : boundingNumber = ℵ₁ := by
    by_contra ne
    exact fail (extension_of_singular_guesses scope (fun _ e => (ne e).elim) hb hc)
  have gap : almostDisjointnessNumber < R0.splittingNumber := by
    by_contra ne
    exact fail (extension_of_singular_guesses scope (fun h => (ne h).elim) hb hc)
  have noP : ¬ HasP := fun p => fail (complete_under_P (fun _ => p) hb hc)
  let bad := {χ : Cardinal.{0} | χ < R0.splittingNumber ∧ χ.IsSingular ∧
    χ.ord.cof = ℵ₀ ∧ ¬ ShelahGuessing.Pr (Order.succ χ) ℵ₁}
  have ne : bad.Nonempty := by
    by_contra empty
    apply fail
    refine extension_of_singular_guesses scope ?_ hb hc
    intro _ _ χ lt hs cf
    have pr : ShelahGuessing.Pr (Order.succ χ) ℵ₁ :=
      not_not.mp fun miss => empty ⟨χ,lt,hs,cf,miss⟩
    exact pr.to_G
  obtain ⟨χ,⟨lt,hs,cf,miss⟩,least⟩ := wellFounded_lt.has_min bad ne
  have big := (singular_above_one hs).le
  have meet : ShelahGuessing.H ℵ₁ χ := scope.elim
    (fun h => meeting_of_lt_aleph_omega_one big (lt.trans h)) (fun h => h.meeting big)
  have noG : ¬ ShelahGuessing.G χ := fun hg => miss (hg.pr big meet)
  have noW : ¬ ShelahGuessing.W χ := fun hw => noG (hw.to_G big meet)
  have noLists : ¬ ShelahGuessing.CoherentLists χ := fun ls => noW (ls.to_W big)
  refine ⟨b,gap,noP,χ,lt,hs,cf,?_,miss,noG,noW,noLists,fun w => noLists (.of_weakSquare w),
    stationary_outside_approachability hs.aleph0_le noW,?_⟩
  · intro ρ low sing count
    exact not_not.mp fun h => least ρ ⟨low.trans lt,sing,count,h⟩ low
  intro h
  exact stationary_diagonal_not_early_of_not_W (aleph_one_le_iff.mp big)
    h.below_successor noW

end InfinitaryCombinatorics.MADTheory.ShelahPlate
