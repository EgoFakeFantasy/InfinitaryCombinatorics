import PureLetters

/-! A common chronological interface for native all-node finite
prefix decisions. The node restriction is the literal tree cone. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable (M : Structure.{u})

set_predicate NodeCone_d / nodeCone_m (T x Q) in M :=
  ⟪∀ y, y ∈ Q ↔ y ∈ T ∧ (y ⊆ x ∨ x ⊆ y)⟫

set_predicate AllNodeReads_d / allNodeReads_m (w C R H T t e) in M :=
  ⟪∀ x ∈ T, t ⊆ x → ∀ n ∈ w, entry_sat_l(x,n,e) →
    ∃ Q ∈ C, NodeCone_d(T,x,Q) ∧
      ∀ i, (i ∈ n ∨ Formula.satisfies_extensionalEq_iff_eq(i,n)) →
        ∃ v ∈ w, Narrow.decides_sat_l(C,R,H,i,v,Q)⟫

end Formalizations.MeetingMADNegativeInner
