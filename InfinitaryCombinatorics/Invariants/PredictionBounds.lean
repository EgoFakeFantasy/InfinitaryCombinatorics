import InfinitaryCombinatorics.Invariants.PredictionNull
import InfinitaryCombinatorics.Invariants.PredictionPacking

/-! Cardinal bounds obtained from the three Galois–Tukey comparisons. -/
namespace InfinitaryCombinatorics.Invariants.Prediction
open Set Cardinal Relational SetIdeal Cichon

theorem upper_of_membership {J : SetIdeal Real₂} (adm : Admissible J)
    (gt : GT (membership J) Predicts) :
    evasionNumber ≤ uniformity J ∧ covering J ≤ predictionNumber := by
  rw [← bounding_membership,← dominating_membership J adm]
  exact ⟨gt.bounding_le ⟨univ,by rw [unbounded_membership]; exact adm.1⟩,
    gt.dominating_le ⟨univ,dominates⟩⟩

theorem evasion_bounds :
    ℵ₁ ≤ additivity nullIdeal ∧ additivity nullIdeal ≤ evasionNumber ∧
      evasionNumber ≤ min (uniformity category) (uniformity nullIdeal) := by
  have l := le_null_inclusion.bounding_le ⟨univ,unbounded⟩
  rw [bounding_inclusion nullIdeal null_admissible] at l
  exact ⟨aleph_one_le_add_null,l,le_min
    (upper_of_membership category_admissible category_le).1
    (upper_of_membership null_admissible null_le).1⟩

theorem prediction_bounds :
    max (covering category) (covering nullIdeal) ≤ predictionNumber ∧
      predictionNumber ≤ SetIdeal.cofinality nullIdeal := by
  have u := le_null_inclusion.dominating_le
    ⟨univ,fun a => ⟨a,mem_univ _,Subset.rfl⟩⟩
  rw [dominating_inclusion] at u
  exact ⟨max_le (upper_of_membership category_admissible category_le).2
    (upper_of_membership null_admissible null_le).2,u⟩

theorem countable_predictable {F : Set (ℕ → ℕ)} (c : F.Countable) :
    ∃ p, ∀ x ∈ F, Predicts x p := by
  by_contra n
  have l : evasionNumber ≤ #F := minimumSize_le (show Relational.Unbounded Predicts F from n)
  exact aleph0_lt_aleph_one.not_ge (evasion_bounds.1.trans (evasion_bounds.2.1.trans
    (l.trans (le_aleph0_iff_set_countable.mpr c))))

theorem countable_evadable {F : Set Predictor} (c : F.Countable) :
    ∃ x, ∀ p ∈ F, ¬ Predicts x p := by
  by_contra! n
  have l : predictionNumber ≤ #F := minimumSize_le (show Dominates Predicts F from n)
  have lower := aleph_one_le_add_null.trans ((add_le_cov null_admissible).trans
    ((le_max_right _ _).trans prediction_bounds.1))
  exact aleph0_lt_aleph_one.not_ge (lower.trans (l.trans (le_aleph0_iff_set_countable.mpr c)))

end InfinitaryCombinatorics.Invariants.Prediction
