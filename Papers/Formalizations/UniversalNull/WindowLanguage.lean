import Formalizations.UniversalNull.ClopenNames

/-! The internal space is the whole power set of omega. The clopens
are singled out by finite dependence, the bit tests and closure
under complements and finite unions. -/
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

set_predicate SamePrefix_d / samePrefix_m (k x y) in M :=
  ⟪(k ∈ x ↔ k ∈ y) ∧ ∀ i ∈ k, (i ∈ x ↔ i ∈ y)⟫

set_predicate ThinCell_d / thinCell_m (k W) in M :=
  ⟪∀ x ∈ W, ∀ y ∈ W, SamePrefix_d(k,x,y)⟫

set_predicate Determined_d / determined_m (w P W) in M :=
  ⟪∃ k ∈ w, ∀ x ∈ P, ∀ y ∈ P, SamePrefix_d(k,x,y) → (x ∈ W ↔ y ∈ W)⟫

set_predicate JoinCell_d / joinCell_m (W V T) in M :=
  ⟪∀ x, (x ∈ T ↔ x ∈ W ∨ x ∈ V)⟫

set_predicate ApartCell_d / apartCell_m (W V) in M :=
  ⟪∀ x ∈ W, x ∉ V⟫

set_predicate BitCell_d / bitCell_m (P n W) in M :=
  ⟪∀ x, x ∈ W ↔ x ∈ P ∧ n ∈ x⟫

set_predicate OppCell_d / oppCell_m (P W V) in M :=
  ⟪∀ x, x ∈ V ↔ x ∈ P ∧ x ∉ W⟫

set_predicate Windows_d / windows_m (w P C E) in M :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ Formula.satisfies_isPowerSet_iff(P,w) ∧
    (∀ x, x ∉ E) ∧ E ∈ C ∧ P ∈ C ∧
    (∀ W ∈ C, W ⊆ P ∧ Determined_d(w,P,W)) ∧
    (∀ n ∈ w, ∃ W ∈ C, BitCell_d(P,n,W)) ∧
    (∀ W ∈ C, ∃ V ∈ C, OppCell_d(P,W,V)) ∧
    (∀ W ∈ C, ∀ V ∈ C, ∃ T ∈ C, JoinCell_d(W,V,T))⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
