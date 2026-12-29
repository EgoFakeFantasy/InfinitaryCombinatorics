import InfinitaryCombinatorics.MAD.BelowFirstLimit
import InfinitaryCombinatorics.MAD.MeetingSchedule
import InfinitaryCombinatorics.PCF.ShelahGuessingCover

/-! # Completely separable extensions from countable meeting families

For ℵ₁ < 𝔟 it suffices to know the countable meeting estimate on
[𝔟,𝔰). In particular the countable covering formula suffices. This
uses the strict inequality even if SSH holds.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal

variable {B : Set (Set ℕ)}

theorem extension_of_meeting {θ : Cardinal.{0}} (ht : θ < boundingNumber)
    (hh : ∀ κ, boundingNumber ≤ κ → κ < R0.splittingNumber → ShelahGuessing.H θ κ)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  refine complete_under_P ?_ hb hc
  intro a
  exact hasP_of_meeting ht (boundingNumber_le_almostDisjointnessNumber.trans_lt a) hh

theorem extension_of_countable_formula (h : CountableCoverFormula.{0})
    (b : ℵ₁ < boundingNumber) (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_meeting b (fun _ l _ => h.meeting (b.le.trans l)) hb hc

theorem extension_of_ssh (h : ShelahStrong.{0}) (b : ℵ₁ < boundingNumber)
    (hb : R0.AlmostDisjoint B) (hc : B.Countable) :
    ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 :=
  extension_of_countable_formula h.countable_formula b hb hc

theorem family_of_ssh (h : ShelahStrong.{0}) (b : ℵ₁ < boundingNumber) :
    ∃ A, CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 := by
  obtain ⟨B,hb,hc⟩ := countable_seed
  obtain ⟨A,_,t⟩ := extension_of_ssh h b hb hc
  exact ⟨A,t⟩

theorem failure_of_extension_under_ssh (h : ShelahStrong.{0})
    (hb : R0.AlmostDisjoint B) (hc : B.Countable)
    (none : ¬ ∃ A, B ⊆ A ∧ CompletelySeparable A) :
    boundingNumber = ℵ₁ ∧ almostDisjointnessNumber < R0.splittingNumber ∧
      ℵ_ (ω+1) ≤ R0.splittingNumber ∧ ¬ HasP := by
  obtain ⟨a,noP,_⟩ := extension_no_complete_implies hb hc none
  refine ⟨le_antisymm (le_of_not_gt ?_) (aleph_one_le_iff.mpr aleph0_lt_boundingNumber),
    a,le_of_not_gt ?_,noP⟩
  · intro b
    obtain ⟨A,sub,cs,_⟩ := extension_of_ssh h b hb hc
    exact none ⟨A,sub,cs⟩
  intro l
  obtain ⟨A,sub,cs,_⟩ := extension_below_first_limit_successor l hb hc
  exact none ⟨A,sub,cs⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
