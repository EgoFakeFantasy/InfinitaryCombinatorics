import Formalizations.UniversalNull.InternalWindows

/-! The internal scale is the ordered additive group of the rationals
with its distinguished unit. Integer multiples are read by induction
over pairs. Every positive denominator has a reciprocal, and every
element has a positive multiple equal to a difference of naturals. -/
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

set_predicate ScaleOrder_d / scaleOrder_m (D L) in M :=
  ⟪(∀ x ∈ D, ¬ EdgeRel_d(L,x,x)) ∧
    (∀ x ∈ D, ∀ y ∈ D, EdgeRel_d(L,x,y) ∨ x = y ∨ EdgeRel_d(L,y,x)) ∧
    ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
      EdgeRel_d(L,x,y) → EdgeRel_d(L,y,z) → EdgeRel_d(L,x,z)⟫

set_predicate ScaleSum_d / scaleSum_m (D A z) in M :=
  ⟪(∀ a ∈ D, ∀ b ∈ D, ∃ c ∈ D, ∀ t ∈ D, (TernaryRel_d(A,a,b,t) ↔ t = c)) ∧
    (∀ a ∈ D, TernaryRel_d(A,a,z,a)) ∧
    (∀ a ∈ D, ∃ b ∈ D, TernaryRel_d(A,a,b,z)) ∧
    ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, TernaryRel_d(A,a,b,c) → TernaryRel_d(A,b,a,c)⟫

set_predicate ScaleAssoc_d / scaleAssoc_m (D A) in M :=
  ⟪∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ x ∈ D, ∀ y ∈ D, ∀ t ∈ D,
    TernaryRel_d(A,a,b,x) → TernaryRel_d(A,b,c,y) →
    TernaryRel_d(A,x,c,t) → TernaryRel_d(A,a,y,t)⟫

set_predicate ScaleShift_d / scaleShift_m (D L A) in M :=
  ⟪∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ x ∈ D, ∀ y ∈ D,
    TernaryRel_d(A,a,c,x) → TernaryRel_d(A,b,c,y) →
    EdgeRel_d(L,a,b) → EdgeRel_d(L,x,y)⟫

set_predicate ArchScale_d / archScale_m (D L A z) in M :=
  ⟪∀ a ∈ D, ∀ b ∈ D, EdgeRel_d(L,z,a) → ∀ R, z ∈ R →
    (∀ x ∈ D, ∀ y ∈ D, x ∈ R → TernaryRel_d(A,x,a,y) → y ∈ R) →
    ∃ y ∈ D, y ∈ R ∧ EdgeRel_d(L,b,y)⟫

set_predicate NextIndex_d / nextIndex_m (n m) in M :=
  ⟪n ∈ m ∧ ∀ t ∈ m, n ∉ t⟫

set_predicate HalfScale_d / halfScale_m (w D A o d) in M :=
  ⟪(∀ n ∈ w, ∃ r ∈ D, ∀ t ∈ D, (EdgeRel_d(d,n,t) ↔ t = r)) ∧
    (∀ n ∈ w, ∀ r ∈ D, (∀ x, x ∉ n) → EdgeRel_d(d,n,r) → TernaryRel_d(A,r,r,o)) ∧
    ∀ n ∈ w, ∀ m ∈ w, ∀ r ∈ D, ∀ s ∈ D,
      NextIndex_d(n,m) → EdgeRel_d(d,n,r) → EdgeRel_d(d,m,s) → TernaryRel_d(A,s,s,r)⟫

set_predicate Repeated_d / repeated_m (w D A z n x y) in M :=
  ⟪∀ R, (∀ i ∈ w, (∀ a, a ∉ i) → EdgeRel_d(R,i,z)) →
    (∀ i ∈ w, ∀ j ∈ w, ∀ r ∈ D, ∀ s ∈ D, NextIndex_d(i,j) →
      EdgeRel_d(R,i,r) → TernaryRel_d(A,r,x,s) → EdgeRel_d(R,j,s)) → EdgeRel_d(R,n,y)⟫

set_predicate Reciprocals_d / reciprocals_m (w D A z o) in M :=
  ⟪∀ n ∈ w, (∃ a, a ∈ n) → ∃ x ∈ D, Repeated_d(w,D,A,z,n,x,o)⟫

set_predicate Fractions_d / fractions_m (w D A z o) in M :=
  ⟪∀ x ∈ D, ∃ n ∈ w, (∃ a, a ∈ n) ∧ ∃ m ∈ w, ∃ k ∈ w, ∃ u ∈ D, ∃ v ∈ D, ∃ t ∈ D,
    Repeated_d(w,D,A,z,n,x,u) ∧ Repeated_d(w,D,A,z,m,o,v) ∧
    Repeated_d(w,D,A,z,k,o,t) ∧ TernaryRel_d(A,u,v,t)⟫

set_predicate Scale_d / scale_m (w D L A z o d) in M :=
  ⟪z ∈ D ∧ o ∈ D ∧ EdgeRel_d(L,z,o) ∧ ScaleOrder_d(D,L) ∧ ScaleSum_d(D,A,z) ∧
    ScaleAssoc_d(D,A) ∧ ScaleShift_d(D,L,A) ∧ ArchScale_d(D,L,A,z) ∧ HalfScale_d(w,D,A,o,d) ∧
    Reciprocals_d(w,D,A,z,o) ∧ Fractions_d(w,D,A,z,o)⟫

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
