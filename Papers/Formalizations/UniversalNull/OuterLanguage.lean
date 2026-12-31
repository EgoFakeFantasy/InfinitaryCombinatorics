import Formalizations.UniversalNull.ProbabilityLanguage

/-! A set of reals is outer null when for every precision it is
covered by a finite-union closed system of clopens, all below
that budget. Universal quantification is over all sets t that
pass the internal probability tests. -/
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

set_predicate JoinClosed_d / joinClosed_m (C S) in M :=
  ⟪∀ W ∈ C, ∀ V ∈ C, ∀ T ∈ C, JoinCell_d(W,V,T) → W ∈ S → V ∈ S → T ∈ S⟫

set_predicate RowSmall_d / rowSmall_m (C D d t j S) in M :=
  ⟪∀ W ∈ C, W ∈ S → BudgetTest_d(D,d,t,j,W)⟫

set_predicate RowCovers_d / rowCovers_m (P C X S) in M :=
  ⟪∀ x ∈ P, x ∈ X → ∃ W ∈ C, W ∈ S ∧ x ∈ W⟫

set_predicate Layer_d / layer_m (P C E D d t X j S) in M :=
  ⟪E ∈ S ∧ JoinClosed_d(C,S) ∧ RowSmall_d(C,D,d,t,j,S) ∧ RowCovers_d(P,C,X,S)⟫

set_predicate Outer_d / outer_m (w P C E D d t X) in M :=
  ⟪X ⊆ P ∧ ∀ j ∈ w, ∃ S, Layer_d(P,C,E,D,d,t,X,j,S)⟫

set_predicate AllLaws_d / allLaws_m (w P C E D L A z o d X) in M :=
  ⟪X ⊆ P ∧ ∀ t, Probability_d(w,P,C,D,L,A,z,o,d,t) → Outer_d(w,P,C,E,D,d,t,X)⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
