import InfinitaryCombinatorics.Forcing.RandomCollision

/-! Countable meets and measurable readings of Baire names. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Random.Product
open MeasureTheory MeasurableSpace ProbabilityTheory Cichon Filter
open scoped ENNReal

variable {I : Type}

theorem value_iInter {X : Type} {J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    {s : J → Set X} (m : ∀ j, MeasurableSet (s j)) :
    value μ (⋂ j, s j) = ⨅ j, value μ (s j) := by
  apply compl_injective
  rw [← value_compl (MeasurableSet.iInter m),compl_iInter,value_union (fun j => (m j).compl),
    compl_iInf]
  exact iSup_congr fun j => value_compl (m j)

noncomputable def realName (i : I) (code : (ℕ → Bool) → ℕ → ℕ) (n a : ℕ) : Algebra I :=
  value (prob I) {x | code (x i) n = a}

theorem realName_valid (i : I) {code : (ℕ → Bool) → ℕ → ℕ} (m : Measurable code) :
    PartitionName (realName i code) := by
  let U (n a : ℕ) := {x : Sample I | code (x i) n = a}
  have ms (n a) : MeasurableSet (U n a) :=
    (((measurable_pi_apply n).comp m).comp (measurable_pi_apply i)) (measurableSet_singleton a)
  constructor
  · intro n
    have all : (⋃ a, U n a) = Set.univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,rfl⟩
    exact (value_union (ms n)).symm.trans ((congrArg (value (prob I)) all).trans (value_top _))
  intro n a b ne
  have empty : U n a ∩ U n b = ∅ := eq_empty_of_forall_notMem fun _ h =>
    ne (Eq.trans (Eq.symm h.1) h.2)
  exact (value_inter (ms n a) (ms n b)).symm.trans ((value_bot
    ((ms n a).inter (ms n b))).mpr (by rw [empty,measure_empty]))

end Random.Product


end InfinitaryCombinatorics.Forcing
