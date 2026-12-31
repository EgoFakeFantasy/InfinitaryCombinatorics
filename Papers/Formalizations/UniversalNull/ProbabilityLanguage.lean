import Formalizations.UniversalNull.WindowLanguage

/-! First-order validity of a probability code. Its entries are
the closed upper cuts of the clopen masses. The diffuse test says
that the maximal mass at some finite depth is below each budget. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable (M : Structure.{u})

set_predicate UnitCut_d / unitCut_m (D L z o t W) in M :=
  ⟪(∀ q ∈ D, EdgeRel_d(t,W,q) → ¬ EdgeRel_d(L,q,z)) ∧
    (∀ q ∈ D, ¬ EdgeRel_d(L,q,o) → EdgeRel_d(t,W,q)) ∧
    ∀ q ∈ D, (EdgeRel_d(t,W,q) ↔
      ∀ r ∈ D, EdgeRel_d(L,q,r) → EdgeRel_d(t,W,r))⟫

set_predicate SumAt_d / sumAt_m (D A t W V T) in M :=
  ⟪∀ q ∈ D, ∀ r ∈ D, ∀ s ∈ D, TernaryRel_d(A,q,r,s) →
    (EdgeRel_d(t,W,q) → EdgeRel_d(t,V,r) → EdgeRel_d(t,T,s)) ∧
    (¬ EdgeRel_d(t,W,q) → ¬ EdgeRel_d(t,V,r) → ¬ EdgeRel_d(t,T,s))⟫

set_predicate Sums_d / sums_m (C D A t) in M :=
  ⟪∀ W ∈ C, ∀ V ∈ C, ∀ T ∈ C,
    ApartCell_d(W,V) → JoinCell_d(W,V,T) → SumAt_d(D,A,t,W,V,T)⟫

set_predicate BudgetTest_d / budgetTest_m (D d t j W) in M :=
  ⟪∃ r ∈ D, EdgeRel_d(d,j,r) ∧ EdgeRel_d(t,W,r)⟫

set_predicate DiffuseTest_d / diffuseTest_m (w C D d t) in M :=
  ⟪∀ j ∈ w, ∃ k ∈ w, ∀ W ∈ C, ThinCell_d(k,W) → BudgetTest_d(D,d,t,j,W)⟫

set_predicate Probability_d / probability_m (w P C D L A z o d t) in M :=
  ⟪(∀ W ∈ C, UnitCut_d(D,L,z,o,t,W)) ∧
    (∀ q ∈ D, (EdgeRel_d(t,P,q) ↔ ¬ EdgeRel_d(L,q,o))) ∧
    Sums_d(C,D,A,t) ∧ DiffuseTest_d(w,C,D,d,t)⟫

set_predicate FairTest_d / fairTest_m (w C D d t) in M :=
  ⟪∀ j ∈ w, ∀ W ∈ C, ThinCell_d(j,W) → BudgetTest_d(D,d,t,j,W)⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
