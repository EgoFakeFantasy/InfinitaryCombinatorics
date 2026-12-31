import Formalizations.UniversalNull.ScaleTranslation
import Formalizations.UniversalNull.ScaleBudgets

/-! Probability and fair-product tests for a scale supplied by an
arbitrary witness of the closed sentence. No regularity of the tested
set is needed in this decoding. -/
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

variable {U : StandardWorld.{u}}

variable (r : Ruler U)

variable (t : U.model.Domain)

theorem Ruler.unit_test (W : Window) :
    UnitCut_d U.model r.D r.L r.z r.o t (U.win W) ↔
    ClosedUnitCut (r.cuts t W) := by
  unfold UnitCut_d ClosedUnitCut Ruler.cuts
  rw [← r.num_zero,← r.num_one]
  simp only [Ruler.forall_num,r.num_lt,not_lt]

theorem Ruler.sum_test (W V T : Window) :
    SumAt_d U.model r.D r.A t (U.win W)
      (U.win V) (U.win T) ↔
    cutSumAt (r.cuts t) W V T := by
  unfold SumAt_d cutSumAt Ruler.cuts
  simp only [Ruler.forall_num,r.num_sum,forall_eq']

theorem Ruler.sums_test :
    Sums_d U.model U.C r.D r.A t ↔ cutSums (r.cuts t) := by
  unfold Sums_d cutSums
  simp only [StandardWorld.forall_clopen,U.apart_iff,U.join_iff,r.sum_test]
  exact forall_congr' fun W => forall_congr' fun V =>
    ⟨fun h d => h _ d rfl,fun h T d e => e ▸ h d⟩

theorem Ruler.diffuse_test :
    DiffuseTest_d U.model U.w U.C r.D r.d t ↔
    ∀ j, ∃ k, ∀ W, Narrow k W → r.cuts t W (precision j) := by
  unfold DiffuseTest_d Ruler.cuts
  simp only [StandardWorld.forall_nat,StandardWorld.exists_nat,StandardWorld.forall_clopen,U.thin_iff,r.budget_iff]

theorem Ruler.probability_test :
    Probability_d U.model U.w U.P
      U.C r.D r.L r.A r.z r.o r.d t ↔ CutValid (r.cuts t) := by
  unfold Probability_d
  rw [StandardWorld.forall_clopen,Ruler.forall_num,r.sums_test,r.diffuse_test]
  apply and_congr (forall_congr' (r.unit_test t))
  apply and_congr_left
  intro _
  apply forall_congr'
  intro q
  rw [← U.full_window,← r.num_one,r.num_lt,not_lt]
  rfl

theorem Ruler.fair_test :
    FairTest_d U.model U.w U.C r.D r.d t ↔
    FairCuts (r.cuts t) := by
  unfold FairTest_d FairCuts Ruler.cuts
  simp only [StandardWorld.forall_nat,StandardWorld.forall_clopen,U.thin_iff,r.budget_iff]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
