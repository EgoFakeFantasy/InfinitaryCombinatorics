import Formalizations.UniversalNull.BalancedSets
import Formalizations.UniversalNull.BudgetSum

/-! A finite subfamily can be enlarged simultaneously without paying
for overlaps more than once. The errors at distinct late indices are
bounded by a single earlier budget. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {ι : Type*} {μ : Measure Bits} [IsProbabilityMeasure μ]
    (V : StandardWorld.{u})

theorem price_tail_sum {j : ι → ℕ} {k : ℕ} (inj : Function.Injective j)
    (late : ∀ i, k+1 ≤ j i) (s : Finset ι) :
    (∑ i ∈ s, (precision (j i) : ℝ)) ≤ (precision k : ℝ) := by
  let f (i : ι) := j i - (k+1)
  have e i : f i + (k+1) = j i := Nat.sub_add_cancel (late i)
  have hf : Function.Injective f := by
    intro i l h
    apply inj
    rw [← e i,← e l,h]
  have a := ENNReal.tsum_comp_le_tsum_of_injective hf (fun n => budget (n + (k+1)))
  simp only [e,budget_shift] at a
  simp only [precision_budget]
  rw [← ENNReal.toReal_sum (f := fun i => budget (j i)) (by intros; simp [budget])]
  exact ENNReal.toReal_mono (by simp [budget]) ((ENNReal.sum_le_tsum s).trans a)

theorem StandardWorld.replace_cost {X O : Set Bits} (a : X ⊆ O) (Y : Set Bits) :
    V.cost μ (O ∪ Y) ≤ V.cost μ (X ∪ Y) + V.cost μ O - V.cost μ X := by
  have s : X ⊆ O ∩ (X ∪ Y) := fun _ h => ⟨a h,.inl h⟩
  have t : O ∪ (X ∪ Y) = O ∪ Y := by rw [← union_assoc,union_eq_self_of_subset_right a]
  have q := V.cost_submodular μ O (X ∪ Y)
  rw [t] at q
  linarith [V.cost_mono μ s]

theorem StandardWorld.finite_cost {X O : ι → Set Bits} {d : ι → ℝ}
    (a : ∀ i, X i ⊆ O i) (m : ∀ i, V.cost μ (O i) ≤ V.cost μ (X i) + d i)
    (s : Finset ι) :
    V.cost μ (⋃ i ∈ s, O i) ≤ V.cost μ (⋃ i ∈ s, X i) + ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have k : (⋃ i ∈ s, X i) ⊆ ⋃ i ∈ s, O i := iUnion₂_mono fun i _ => a i
    have p := V.replace_cost (μ := μ) (a i) (⋃ j ∈ s, O j)
    have q := V.replace_cost (μ := μ) k (X i)
    rw [union_comm _ (X i),union_comm _ (X i)] at q
    rw [Finset.set_biUnion_insert,Finset.set_biUnion_insert,Finset.sum_insert hi]
    linarith [m i]

theorem StandardWorld.finite_open {O : ι → Set Bits} (h : ∀ i, V.codedOpen (O i))
    (s : Finset ι) : V.codedOpen (⋃ i ∈ s, O i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : V.openRow V.E = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x p
      obtain ⟨W,b,_⟩ := (V.open_mem _ _).mp p
      exact V.windows.2.2.1 _ b
    simpa [e] using V.code_row V.E
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact V.union_open (h i) ih

theorem StandardWorld.cost_open {O : Set Bits} (h : V.codedOpen O) :
    V.cost μ O = μ.real O :=
  (V.cost_le μ h Subset.rfl).antisymm
    (ENNReal.toReal_mono (V.outer_finite μ O) (V.measure_le_outer μ O))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
