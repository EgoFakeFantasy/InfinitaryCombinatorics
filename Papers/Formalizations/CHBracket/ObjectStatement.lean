import InfinitaryCombinatorics.Forcing.Boolean.SecondCardinal

/-!
# Two pure-membership sentences in YesMetaZFC

A colouring is a ternary relation, read on the specified domain.
It is total, symmetric, and single-valued there. Its diagonal values
can be chosen arbitrarily and are never counted as hits. The subsets
quantified over are internally equinumerous with the first uncountable
ordinal. The continuum is the next cardinal in both sentences.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Edge_d / edge_m (R x y n) in M using I :=
  ⟪∃ t, kpair_sat_l(t,x,y) ∧ Formula.satisfies_orderedPairMem_iff(t,n,R)⟫

set_predicate Paint_d / paint_m (w c R) in M using I :=
  ⟪∀ x ∈ c, ∀ y ∈ c,
    (∃ n ∈ w, edge_sat_l(R,x,y,n)) ∧
    (∀ n ∈ w, edge_sat_l(R,x,y,n) → edge_sat_l(R,y,x,n)) ∧
    ∀ n ∈ w, ∀ m ∈ w, edge_sat_l(R,x,y,n) → edge_sat_l(R,x,y,m) →
      Formula.satisfies_extensionalEq_iff_eq(n,m)⟫

set_predicate Hit_d / hit_m (R A n) in M using I :=
  ⟪∃ x ∈ A, ∃ y ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ edge_sat_l(R,x,y,n)⟫

set_predicate Rainbow_d / rainbow_m (w k c) in M using I :=
  ⟪∃ R, paint_sat_l(w,c,R) ∧ ∀ A, A ⊆ c → Formula.satisfies_equinumerous_iff(k,A) →
    ∀ n ∈ w, hit_sat_l(R,A,n)⟫

set_predicate Background_d / background_m (w k c P) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧ nextCard_sat_l(k,c) ∧
    Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isCardinalOf_iff(c,P)⟫

set_predicate ExistsStrong_d / existsStrong_m () bound in M using I :=
  ⟪∃ w k c P, background_sat_l(w,k,c,P) ∧ rainbow_sat_l(w,k,c)⟫

set_predicate NoStrong_d / noStrong_m () bound in M using I :=
  ⟪∃ w k c P, background_sat_l(w,k,c,P) ∧ ¬ rainbow_sat_l(w,k,c)⟫

end

def allColors : Sentence := ⟨existsStrong_m,existsStrong_m_freeClosed⟩
def missing : Sentence := ⟨noStrong_m,noStrong_m_freeClosed⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
