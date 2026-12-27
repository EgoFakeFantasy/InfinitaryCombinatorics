import Formalizations.MeetingMADAdditive.Compression
import Formalizations.MeetingMADAdditive.Exclusion

namespace Formalizations.MeetingMADAdditive
open Set Cardinal
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open InfinitaryCombinatorics.MADTheory
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

/-- The literal second side of the classification. Positivity of every
weight, properness and tallness are required, not just a name or an
abstract P-ideal. -/
def SummableBelow {X : Type} (J : SetIdeal X) : Prop :=
  ∃ v : ℕ → ℝ≥0, (∀ n, 0 < v n) ∧
    (summableIdeal v).IsProper ∧ Tall (summableIdeal v) ∧
    Katetov (summableIdeal v) J

theorem summableBelow_incompatible_edFin {X : Type} {J : SetIdeal X}
    (h : SummableBelow J) : ¬ Katetov J edFinIdeal := by
  obtain ⟨v,_,_,ht,hv⟩ := h
  intro hj
  exact tall_summable_not_katetov_edFin v ht (hv.trans hj)

/-- Exact exhaustive alternatives for every proper additive fragmented
ideal on the whole actual tagged finite-row domain. -/
theorem additive_dichotomy {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) :
    (Katetov (additiveIdeal C w) edFinIdeal ∨ SummableBelow (additiveIdeal C w)) ∧
    ¬ (Katetov (additiveIdeal C w) edFinIdeal ∧ SummableBelow (additiveIdeal C w)) := by
  classical
  refine ⟨?_,fun h => summableBelow_incompatible_edFin h.2 h.1⟩
  by_cases bound : ∃ M : ℝ≥0, ∀ p, w p ≤ M
  · by_cases hhigh : ∃ ε : ℝ≥0, 0 < ε ∧ ¬ (additiveIdeal C w).Small (· ∈ high C w ε)
    · obtain ⟨ε,hε,h⟩ := hhigh
      exact Or.inl (high_positive_katetov_edFin bound hε h)
    · apply Or.inr
      exact small_highs_summable_below hp bound (by
        intro ε he
        by_contra h
        exact hhigh ⟨ε,he,h⟩)
  · exact Or.inl ((unbounded_weights_katetov_fin bound).trans fin_katetov_edFin)

theorem additive_edFin_iff_no_summable {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) :
    Katetov (additiveIdeal C w) edFinIdeal ↔ ¬ SummableBelow (additiveIdeal C w) := by
  refine ⟨fun h k => summableBelow_incompatible_edFin k h,?_⟩
  intro h
  rcases (additive_dichotomy hp).1 with e | e
  · exact e
  · exact (h e).elim

/-- The first side actually excludes EVERY native tall summable weight
presentation, even if zero entries were allowed. The other side already
supplies a positive proper sequence, so this stronger formulation is
equivalent without a normalization hypothesis. -/
theorem additive_edFin_iff_no_any_tall_summable {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) :
    Katetov (additiveIdeal C w) edFinIdeal ↔
      ¬ ∃ v : ℕ → ℝ≥0, Tall (summableIdeal v) ∧
        Katetov (summableIdeal v) (additiveIdeal C w) := by
  refine ⟨?_,?_⟩
  · rintro h ⟨v,ht,hK⟩
    exact tall_summable_not_katetov_edFin v ht (hK.trans h)
  · intro h
    rcases (additive_dichotomy hp).1 with e | e
    · exact e
    · obtain ⟨v,_,_,ht,hK⟩ := e
      exact (h ⟨v,ht,hK⟩).elim

theorem additive_nontall_katetov_fin {C : RowSystem} {w : Point C → ℝ≥0}
    (h : ¬ Tall (additiveIdeal C w)) :
    Katetov (additiveIdeal C w) (finiteSet ℕ) :=
  unbounded_weights_katetov_fin (fun bound => h (bounded_weights_tall bound))

/-- Within the tall case, the ED_fin side is characterized by exactly
one positive threshold of singletons, not a uniform estimate imposed on
all rows. -/
theorem additive_tall_edFin_iff_positive_high {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) (ht : Tall (additiveIdeal C w)) :
    Katetov (additiveIdeal C w) edFinIdeal ↔
      ∃ ε : ℝ≥0, 0 < ε ∧ ¬ (additiveIdeal C w).Small (· ∈ high C w ε) := by
  have bound := additive_tall_iff.mp ht
  refine ⟨?_,fun ⟨ε,he,h⟩ => high_positive_katetov_edFin bound he h⟩
  intro h
  by_contra hn
  have all : ∀ ε : ℝ≥0, 0 < ε → (additiveIdeal C w).Small (· ∈ high C w ε) := by
    intro ε he
    by_contra k
    exact hn ⟨ε,he,k⟩
  exact summableBelow_incompatible_edFin (small_highs_summable_below hp bound all) h

/-- Transfer to the positive no-reduction branch, using the native
fixed square maximum as well as ED_fin directly. -/
theorem additive_edFin_side_transfer {C : RowSystem} {w : Point C → ℝ≥0}
    {A : Set (Set ℕ)} (hA : ¬ Katetov (generatedIdeal A) edFinIdeal)
    (hJ : Katetov (additiveIdeal C w) edFinIdeal) :
    ¬ Katetov (generatedIdeal A) (additiveIdeal C w) :=
  fun h => hA (h.trans hJ)

theorem additive_square_side_transfer {C : RowSystem} {w : Point C → ℝ≥0}
    {A : Set (Set ℕ)} (hA : ¬ Katetov (generatedIdeal A) squareIdeal)
    (hJ : Katetov (additiveIdeal C w) edFinIdeal) :
    ¬ Katetov (generatedIdeal A) (additiveIdeal C w) :=
  additive_edFin_side_transfer (fun h => hA (h.trans edFin_katetov_square)) hJ

theorem additive_nontall_every_mad {C : RowSystem} {w : Point C → ℝ≥0}
    {A : Set (Set ℕ)} (hA : MAD A) (hJ : ¬ Tall (additiveIdeal C w)) :
    ¬ Katetov (generatedIdeal A) (additiveIdeal C w) := by
  intro h
  exact (mad_iff_not_katetov_fin hA.1).mp hA
    (h.trans (additive_nontall_katetov_fin hJ))

/-- Pure reduction transfer on the other side; a separate forcing
theorem may supply the antecedent for each MAD, but no model is asserted
or assumed here. -/
theorem additive_summable_side_transfer {C : RowSystem} {w : Point C → ℝ≥0}
    {A : Set (Set ℕ)} (hJ : SummableBelow (additiveIdeal C w))
    (hA : ∀ v : ℕ → ℝ≥0, (∀ n, 0 < v n) →
      (summableIdeal v).IsProper → Tall (summableIdeal v) →
        Katetov (generatedIdeal A) (summableIdeal v)) :
    Katetov (generatedIdeal A) (additiveIdeal C w) := by
  obtain ⟨v,hv,hp,ht,hk⟩ := hJ
  exact (hA v hv hp ht).trans hk

end Formalizations.MeetingMADAdditive