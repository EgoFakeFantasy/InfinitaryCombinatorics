import InfinitaryCombinatorics.MAD.CompleteCriticalGuesses
import InfinitaryCombinatorics.MAD.CompleteSingularGuesses

/-!
# Separating ordinary meeting failures from local guessing failures

The first case stops at the first failed ordinary meeting estimate.
In the second case all the required ordinary estimates hold, so the
least bad singular predecessor must also fail W. A strictly local
covering bound there suffices for the obstruction to early approximations.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal PCF Invariants
open ShelahGuessing (G H Pr W Level)
variable {B : Set (Set ℕ)}

private theorem short_covers {χ : Cardinal.{0}} (inf : ℵ₀ ≤ χ) (ok : ¬ LowerCoverGap χ) :
    ∀ μ < χ, ℵ₀ < μ → countableCof μ < Order.succ χ := by
  intro μ lt high
  by_contra bad
  obtain ⟨ρ,_,hs,cf,jump,below⟩ := first_countableCof_obstruction (isRegular_succ inf)
    (fun h => bad (h μ (lt.trans (Order.lt_succ _)) high))
  have le : ρ ≤ μ := le_of_not_gt fun l => bad (below μ l high)
  exact ok ⟨ρ,le.trans_lt lt,hs,cf,Order.succ_le_iff.mp jump⟩

theorem first_critical_extension_obstruction
    (upper : boundingNumber = ℵ₁ →
      R0.splittingNumber < ℵ_ ((Order.succ (ℵ₁ : Cardinal.{0})).ord))
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (fail : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠) :
    almostDisjointnessNumber < R0.splittingNumber ∧ ¬ HasP ∧
    ((∃ χ ≤ R0.splittingNumber, (χ < R0.splittingNumber ∨ boundingNumber = ℵ₁) ∧
        χ.IsSingular ∧ χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ ∧
        (∀ ρ, ℵ₁ ≤ ρ → ρ < χ → H ℵ₁ ρ) ∧ ¬ H ℵ₁ χ ∧ ¬ G χ ∧ ¬ Pr (Order.succ χ) ℵ₁) ∨
     (boundingNumber = ℵ₁ ∧ (∀ μ, ℵ₁ ≤ μ → μ ≤ R0.splittingNumber → H ℵ₁ μ) ∧
       ∃ χ < R0.splittingNumber, χ.IsSingular ∧
        (χ.ord.cof = ℵ₀ ∨ (χ.ord.cof = ℵ₁ ∧ LowerCoverGap χ)) ∧
        (∀ ρ < χ, ρ.IsSingular → Pr (Order.succ ρ) ℵ₁) ∧
        ¬ Pr (Order.succ χ) ℵ₁ ∧ ¬ G χ ∧ ¬ W χ ∧ ¬ ShelahGuessing.CoherentLists χ ∧
        ¬ WeakSquare χ ∧
        (∀ F : Level χ → Set (Level χ), (∀ i, ApproachabilitySmall (F i)) →
          IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧ ∀ i < γ, γ ∉ F i}) ∧
        (¬ LowerCoverGap χ →
          ∀ F : Level χ → Level χ → Level χ → Set (Level χ), (∀ i, NarrowSlices (F i)) →
          IsStationary {γ : Level χ | Order.cof (Iio γ) = ℵ₁ ∧
            ∀ i < γ, ¬ EarlyApproximation (F i) γ}))) := by
  have gap : almostDisjointnessNumber < R0.splittingNumber := by
    by_contra no
    exact fail (complete_under_P (fun h => (no h).elim) hb hc)
  have noP : ¬ HasP := fun p => fail (complete_under_P (fun _ => p) hb hc)
  refine ⟨gap,noP,?_⟩
  by_cases early : ∃ μ ≤ R0.splittingNumber, ℵ₁ ≤ μ ∧
      (μ < R0.splittingNumber ∨ boundingNumber = ℵ₁) ∧ ¬ H ℵ₁ μ
  · obtain ⟨μ,le,lo,scope,miss⟩ := early
    obtain ⟨χ,sub,all⟩ := first_nonmeeting lo miss
    exact Or.inl ⟨χ,sub.trans le,scope.imp_left (fun lt => sub.trans_lt lt),all⟩
  have b : boundingNumber = ℵ₁ := by
    rcases (aleph_one_le_iff.mpr aleph0_lt_boundingNumber).eq_or_lt with eq | high
    · exact eq.symm
    apply False.elim
    apply fail
    refine extension_of_meeting high ?_ hb hc
    intro μ lo lt
    exact not_not.mp fun miss => early ⟨μ,lt.le,high.le.trans lo,Or.inl lt,miss⟩
  have meet (μ) (lo : ℵ₁ ≤ μ) (le : μ ≤ R0.splittingNumber) : H ℵ₁ μ :=
    not_not.mp fun miss => early ⟨μ,le,lo,Or.inr b,miss⟩
  have high := b.symm.trans_lt (boundingNumber_le_almostDisjointnessNumber.trans_lt gap)
  let bad := {χ : Cardinal.{0} | χ < R0.splittingNumber ∧ χ.IsSingular ∧ ¬ G χ}
  have ne : bad.Nonempty := by
    by_contra none
    apply noP
    exact (hasP_iff_below_second_index b high (upper b)).mpr
      ⟨meet,fun χ lt hs => not_not.mp fun miss => none ⟨χ,lt,hs,miss⟩⟩
  obtain ⟨χ,⟨lt,hs,noG⟩,least⟩ := wellFounded_lt.has_min bad ne
  have big := (singular_above_one hs).le
  have noW : ¬ W χ := fun w => noG (w.to_G big (meet χ big lt.le))
  have noLists : ¬ ShelahGuessing.CoherentLists χ := fun ls => noW (ls.to_W big)
  refine Or.inr ⟨b,meet,χ,lt,hs,critical_of_not_g hs (lt.trans (upper b)) noG,?_,
    fun p => noG p.to_G,noG,noW,noLists,fun s => noLists (.of_weakSquare s),
    stationary_outside_approachability hs.aleph0_le noW,?_⟩
  · intro ρ below sing
    apply (ShelahGuessing.g_iff_pr_of_aleph_one_le (singular_above_one sing).le).mp
    exact not_not.mp fun miss => least ρ ⟨below.trans lt,sing,miss⟩ below
  intro ok
  exact stationary_diagonal_not_early_of_not_W (aleph_one_le_iff.mp big)
    (short_covers hs.aleph0_le ok) noW

end InfinitaryCombinatorics.MADTheory.ShelahPlate
