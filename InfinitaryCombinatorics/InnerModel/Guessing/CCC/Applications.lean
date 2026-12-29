import InfinitaryCombinatorics.InnerModel.Guessing.CCC.Native
import InfinitaryCombinatorics.PCF.CCCLinked
import InfinitaryCombinatorics.Forcing.Random

/-! # Ccc preservation at singular predecessors of countable cofinality

One presentation works simultaneously for every cardinal and every
positive condition. The last two applications use the chain condition
of the original Boolean algebra or random forcing preorder.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing.CCC
open Set Cardinal ShelahGuessing
open InfinitaryCombinatorics.Constructible.Universe
open MeasureTheory
universe u

variable {P : Type u} [Preorder P]

/-- The preservation theorem at countable width, together with the
all-width conclusion under pp-SSH. Failure of G needs no arithmetic
assumption in the ground universe. -/
def Preserves (P : Type u) [Preorder P] : Prop :=
  ∃ a : Presents P (ordinals.val (#P).ord),
    (PCF.ShelahStrong.{u} → ∀ p, ForcesSSH a p) ∧
    (PCF.CountableCoverFormula.{u} → ∀ p, ForcesCountableCover a p) ∧
    (∀ χ : Cardinal.{u}, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ¬ G χ → ∀ p, ForcesFailure a p false χ ℵ₀) ∧
    (PCF.CountableCoverFormula.{u} → ∀ χ : Cardinal.{u}, χ.IsSingular → χ.ord.cof = ℵ₀ →
      ¬ Pr (Order.succ χ) ℵ₁ → ∀ p, ForcesFailure a p true χ ℵ₀)

theorem ccc_preservation (h : InfinitaryCombinatorics.Forcing.CCC P) : Preserves P := by
  obtain ⟨a⟩ := Presents.exists_ordinal P
  refine ⟨a,fun ssh p => forces_ssh_of_ssh a p h ssh,
    fun cov p => forces_countable_of_countable a p h cov,?_,?_⟩
  · intro χ hs cf bad p
    have hc := aleph_one_le_iff.mpr (cf.symm.trans_lt hs.cof_ord_lt)
    simpa only [cf] using forces_not_g a p h hc bad
  intro cov χ hs cf bad p
  have hc := aleph_one_le_iff.mpr (cf.symm.trans_lt hs.cof_ord_lt)
  simpa only [cf] using forces_not_pr_of_countable a p h cov hc bad

/-- A single presentation for all ground ladder systems, both targets
and every positive condition, with no cofinality restriction on χ. -/
theorem ccc_ladder_obstructions (h : InfinitaryCombinatorics.Forcing.CCC P) :
    ∃ a : Presents P (ordinals.val (#P).ord),
      ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ →
        StrongADLadders χ → ∀ p, ForcesBoth a p χ χ.ord.cof := by
  obtain ⟨a⟩ := Presents.exists_ordinal P
  exact ⟨a,fun _ hc small ad p => forces_both_from_ladders a p h hc small ad⟩

theorem boolean_preservation {A : Type u} [CompleteBooleanAlgebra A]
    (h : InfinitaryCombinatorics.Forcing.ChainCondition ℵ₁ A) :
    Preserves {b : A // b ≠ ⊥} :=
  ccc_preservation (PCF.positive_ccc fun S pos anti =>
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (h S pos anti)))

theorem random_preservation {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : Preserves (InfinitaryCombinatorics.Forcing.Random.Poset μ) :=
  ccc_preservation (InfinitaryCombinatorics.Forcing.Random.ccc μ)

end InfinitaryCombinatorics.DoddJensen.Guessing.CCC
