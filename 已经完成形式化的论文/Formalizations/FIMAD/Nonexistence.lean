import Formalizations.FIMAD.SeparationBounding
import InfinitaryCombinatorics.Invariants.MAD
import Formalizations.R0.CountableCompletion

/-! Diagonal non-maximality, `b ≤ a`, the consequences excluding infinite FI MAD families, and
arbitrary labels below `ap`. -/

namespace InfinitaryCombinatorics.Formalizations.FIMAD
open Set Cardinal
open InfinitaryCombinatorics.Formalizations.R0 (partitionPart partitionOwner partitionPart_almostEqual partitionPart_infinite almostDisjointnessNumber exists_minimum_mad_nat)

export InfinitaryCombinatorics.Invariants (
  infinite_ad_not_mad_of_bounding
  boundingNumber_le_mad_card
  boundingNumber_le_almostDisjointnessNumber)

def ExistsFIMAD : Prop := ∃ M : Set (Set ℕ), MAD M ∧ R0.FinIntersecting M

/-- Full nonexistence theorem with both ap and b inequalities exposed. -/
theorem no_fi_mad_of_s_lt_ap_and_b
    (hsep : R0.splittingNumber < almostDisjointSeparationNumber)
    (hbound : R0.splittingNumber < boundingNumber) : ¬ ExistsFIMAD := by
  rintro ⟨M,hM,hFI⟩
  exact not_finIntersecting_of_large hM.1.2
    (hbound.le.trans (boundingNumber_le_mad_card hM)) hsep hbound hFI

/-- The manuscript's stated nonexistence theorem, with ap ≤ b proved internally. -/
theorem no_fi_mad_of_s_lt_ap
    (hsep : R0.splittingNumber < almostDisjointSeparationNumber) : ¬ ExistsFIMAD :=
  no_fi_mad_of_s_lt_ap_and_b hsep (hsep.trans_le almostDisjointSeparationNumber_le_boundingNumber)

theorem fi_mad_implies_ap_le_s
    (h : ExistsFIMAD) : almostDisjointSeparationNumber ≤ R0.splittingNumber := by
  by_contra hn
  exact no_fi_mad_of_s_lt_ap (lt_of_not_ge hn) h

/-- Arbitrary trace labels, including the empty positive fiber. -/
theorem arbitrary_labels_below_ap {A : Set (Set ℕ)} (hA : R0.AlmostDisjoint A)
    (hcard : #A < almostDisjointSeparationNumber) (S : A → Set ℕ) :
    ∃ C : R0.FinSequence ℕ, ∀ a : A, EventuallyEqual (R0.trace C a) (S a) := by
  classical
  have hb := bounding_of_card_lt (hcard.trans_le almostDisjointSeparationNumber_le_boundingNumber)
  have hsep := weaklySeparable_of_card_lt hA.2 hcard
  have hnot := infinite_ad_not_mad_of_bounding hA hb
  have horth : ∃ X : Set ℕ, X.Infinite ∧ ∀ a ∈ A, (X ∩ a).Finite := by
    by_contra hn
    push Not at hn
    apply hnot
    refine ⟨hA,?_⟩
    intro X hX
    obtain ⟨a,ha,h⟩ := hn X hX
    exact ⟨a,ha,h⟩
  obtain ⟨Y,hY,hYA⟩ := horth
  have htest (n) : ∃ X : Set ℕ, X.Infinite ∧ ∀ a : A, (a.val ∩ X).Infinite ↔ n ∈ S a := by
    by_cases hn : ∃ a : A, n ∈ S a
    · let B : Set (Set ℕ) := {a | ∃ ha : a ∈ A, n ∈ S ⟨a,ha⟩}
      obtain ⟨X,hX⟩ := hsep B (fun _ h => h.choose)
      have hh (a : A) : (a.val ∩ X).Infinite ↔ n ∈ S a := by simpa [B] using hX a a.property
      obtain ⟨a,ha⟩ := hn
      exact ⟨X,((hh a).mpr ha).mono inter_subset_right,hh⟩
    · refine ⟨Y,hY,?_⟩
      intro a
      constructor
      · intro h
        exact False.elim (h (by simpa [inter_comm] using hYA a a.property))
      · intro ha
        exact False.elim (hn ⟨a,ha⟩)
  choose X hX ht using htest
  exact uniform_trace_coding A hb S X hX (fun a n => ht n a)

end InfinitaryCombinatorics.Formalizations.FIMAD
