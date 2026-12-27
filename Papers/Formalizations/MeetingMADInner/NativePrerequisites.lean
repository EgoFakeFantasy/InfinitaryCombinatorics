import InfinitaryCombinatorics.InnerModel.Lists.Hulls.NativeSingularWeak
import InfinitaryCombinatorics.InnerModel.Guessing.NativeMeeting
import Formalizations.MeetingMADInner.CardinalConditions

/-! # Native inner-model prerequisites for meeting-MAD scheduling

These lemmas use the ambient weak-square theorem in IC #644, not a
conditional transfer from a core-model square assumption. -/

namespace Formalizations.MeetingMADInner
open Cardinal Set
open InfinitaryCombinatorics
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.ShelahGuessing
open InfinitaryCombinatorics.PCF
universe u

theorem weakSquare_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    {κ : Cardinal.{u}} (hs : κ.IsSingular) : WeakSquare κ :=
  DoddJensen.Guessing.singular_weak_squares_of_no_inner_measurable no κ hs

theorem countableCoverFormula_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u}) :
    CountableCoverFormula.{u} :=
  (DoddJensen.ssh no).countable_formula

theorem countableCover_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    {X : Type u} (s : Set X) :
    ∃ F : Set (Set X), #F ≤ Order.succ #s ∧
      (∀ t ∈ F, t ⊆ s ∧ #t = ℵ₀) ∧
      ∀ A ⊆ s, #A = ℵ₀ → ∃ t ∈ F, A ⊆ t :=
  (countableCoverFormula_of_noInnerMeasurable no).cover_subset s

theorem meeting_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    {κ : Cardinal.{u}} (hk : ℵ₁ ≤ κ) : H ℵ₁ κ :=
  DoddJensen.Guessing.meeting_of_no_inner_measurable no hk

theorem pr_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    {κ : Cardinal.{u}} (hs : κ.IsSingular) (hk : ℵ₁ ≤ κ) :
    Pr (Order.succ κ) ℵ₁ :=
  pr_of_weakSquare hk (meeting_of_noInnerMeasurable no hk)
    (weakSquare_of_noInnerMeasurable no hs)

theorem innerMeasurable_of_no_pr {κ : Cardinal.{u}} (hs : κ.IsSingular)
    (hk : ℵ₁ ≤ κ) (fail : ¬ Pr (Order.succ κ) ℵ₁) : HasInnerMeasurable.{u} :=
  Classical.byContradiction fun no => fail (pr_of_noInnerMeasurable no hs hk)

/-- All local successor tables above uncountable predecessors, using the
regular construction or the ambient singular weak-square theorem. -/
theorem pr_all_predecessors_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    {κ : Cardinal.{u}} (hk : ℵ₁ < κ) : Pr (Order.succ κ) ℵ₁ := by
  rcases isRegular_or_isSingular (aleph0_lt_aleph_one.trans hk).le with hr | hs
  · exact regular_local_table (countableCoverFormula_of_noInnerMeasurable no) hr hk
  · exact pr_of_noInnerMeasurable no hs hk.le

/-- Exactly the three combinatorial assumptions of Proposition 9.1.
No assertion about the subsequent MAD construction is packed into them. -/
structure Prop91Inputs (μ : Cardinal.{u}) : Prop where
  meet : ∀ κ : Cardinal.{u}, ℵ₁ < κ → κ < μ → H ℵ₁ κ
  square : ∀ κ : Cardinal.{u}, κ.IsSingular → κ < μ → WeakSquare κ
  exceptional : ∃ j : Exceptional μ → Cardinal.{u}, Function.Injective j ∧
    ∀ γ, j γ < μ ∧ j γ < γ.val

theorem prop91Inputs_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{u})
    (μ : Cardinal.{u}) : Prop91Inputs μ :=
  ⟨fun _ hk _ => meeting_of_noInnerMeasurable no hk.le,
    fun _ hs _ => weakSquare_of_noInnerMeasurable no hs,
    exceptional_injection (countableCoverFormula_of_noInnerMeasurable no) μ⟩

/-- A countable-cover failure at a proper initial segment already has
the measurable-inner-model lower bound. -/
theorem innerMeasurable_of_bad_cover {ρ : Cardinal.{u}}
    (hρ : ℵ₀ < ρ) (hc : ℵ₀ < ρ.ord.cof) (fail : countableCof ρ ≠ ρ) :
    HasInnerMeasurable.{u} :=
  Classical.byContradiction fun no => fail
    (countableCof_eq_of_uncountable_cof (countableCoverFormula_of_noInnerMeasurable no) hρ hc)

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.weakSquare_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.countableCover_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.meeting_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.pr_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.innerMeasurable_of_no_pr
#print axioms Formalizations.MeetingMADInner.pr_all_predecessors_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.prop91Inputs_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.innerMeasurable_of_bad_cover
