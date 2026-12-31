import Formalizations.UniversalNull.ScaleLanguage
import Formalizations.UniversalNull.OuterLanguage

/-! Use one and the same index set I in both clauses. An arbitrary
set F is read as a relation on I by the whole Cantor space, so this
ranges over every indexed family. A fiber is allowed to be empty. -/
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

set_predicate FiberSet_d / fiberSet_m (P F i X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ EdgeRel_d(F,i,x)⟫

set_predicate TotalSet_d / totalSet_m (P I F X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ ∃ i ∈ I, EdgeRel_d(F,i,x)⟫

set_predicate HaarBreak_d / haarBreak_m (w P C E D d t I F) in M :=
  ⟪(∀ i ∈ I, ∀ X, FiberSet_d(P,F,i,X) → Outer_d(w,P,C,E,D,d,t,X)) ∧
    ∃ X, TotalSet_d(P,I,F,X) ∧ ¬ Outer_d(w,P,C,E,D,d,t,X)⟫

set_predicate UniversalRows_d / universalRows_m (w P C E D L A z o d I F) in M :=
  ⟪∀ i ∈ I, ∀ X, FiberSet_d(P,F,i,X) → AllLaws_d(w,P,C,E,D,L,A,z,o,d,X)⟫

set_predicate UniversalClosed_d / universalClosed_m (w P C E D L A z o d I) in M :=
  ⟪∀ F, UniversalRows_d(w,P,C,E,D,L,A,z,o,d,I,F) →
    ∀ X, TotalSet_d(P,I,F,X) → AllLaws_d(w,P,C,E,D,L,A,z,o,d,X)⟫

set_predicate StrictWindow_d / strictWindow_m (w P C E D L A z o d t I F) in M :=
  ⟪Windows_d(w,P,C,E) ∧ Scale_d(w,D,L,A,z,o,d) ∧
    Probability_d(w,P,C,D,L,A,z,o,d,t) ∧ FairTest_d(w,C,D,d,t) ∧
    HaarBreak_d(w,P,C,E,D,d,t,I,F) ∧ UniversalClosed_d(w,P,C,E,D,L,A,z,o,d,I)⟫

set_predicate StrictAdditivity_d / strictAdditivity_m () bound in M :=
  ⟪∃ w P C E D L A z o d t I F, StrictWindow_d(w,P,C,E,D,L,A,z,o,d,t,I,F)⟫

def strictAdditivity : Sentence := ⟨strictAdditivity_m,strictAdditivity_m_freeClosed⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
