import Formalizations.CHBracket.AlternatingRule

/-!
# Binary tests on a perfect condition

A positive answer asks for an entire level of the condition to lie
in the test. A negative answer excludes the test altogether. Each
finite set of words of a single length represents the corresponding
clopen test with these conventions.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Last
open Object
variable {F H U V D W L c d a b w p q x y : S.Domain}
variable {G K T u v i j k n z : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Yes_d / yes_m (w p k) in S using I :=
  ⟪∃ n ∈ w, ∀ s ∈ p, Formula.satisfies_isSequenceOfLength_iff(s,n) → s ∈ k⟫

set_predicate No_d / no_m (p k) in S :=
  ⟪∀ s ∈ p, ¬ s ∈ k⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Answers_d / answers_m (w V H p) in S using I :=
  ⟪∀ k ∈ V, (k ∈ H → Yes_d(w,p,k)) ∧ (¬ k ∈ H → No_d(p,k))⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Tests_d / tests_m (w B R L) in S using I :=
  ⟪∀ p ∈ B, ∃ V ∈ L, ∀ H, H ⊆ V →
    ∃ q ∈ B, rd_entry0_sat_l(q,p,R) ∧ Answers_d(w,V,H,q)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Accept_d / accept_m (w K F G i p) in S using I :=
  ⟪∀ k ∈ K, (rd_entry0_sat_l(i,k,F) → Yes_d(w,p,k)) ∧
    (rd_entry0_sat_l(i,k,G) → No_d(p,k))⟫

set_predicate Fits_d / fits_m (K F G i V) in S :=
  ⟪∀ k ∈ K, (rd_entry0_sat_l(i,k,F) ∨ rd_entry0_sat_l(i,k,G)) → k ∈ V⟫

set_predicate Repeats_d / repeats_m (X K L F G) in S :=
  ⟪∀ V ∈ L, ∀ i ∈ X, ∃ j ∈ X, i ∈ j ∧ Fits_d(K,F,G,j,V)⟫

set_predicate Consistent_d / consistent_m (X K F G) in S :=
  ⟪∀ i ∈ X, ∀ k ∈ K, rd_entry0_sat_l(i,k,F) → ¬ rd_entry0_sat_l(i,k,G)⟫

set_predicate Opposite_d / opposite_m (K F G i j) in S :=
  ⟪∃ k ∈ K, (rd_entry0_sat_l(i,k,F) ∧ rd_entry0_sat_l(j,k,G)) ∨
    (rd_entry0_sat_l(i,k,G) ∧ rd_entry0_sat_l(j,k,F))⟫

set_predicate Linked_d / linked_m (X K F G W) in S :=
  ⟪∀ i ∈ X, ∀ j ∈ X, ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) →
    Opposite_d(K,F,G,i,j) ∨ rd_entry0_sat_l(i,j,W)⟫

set_predicate Data_d / data_m (X K L F G W) in S :=
  ⟪Repeats_d(X,K,L,F,G) ∧ Consistent_d(X,K,F,G) ∧ Linked_d(X,K,F,G,W)⟫

end Last
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
