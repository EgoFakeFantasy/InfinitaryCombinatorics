import Formalizations.CHBracket.CutRaise

/-!
# Splitting and joining at a successor cut

This is an intrinsic condition on the numbered order and two cuts. It
does not refer to trees or names and is absolute for transitive models.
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}

set_predicate Disjoint_d / disjointRows_m (B R p q) in S :=
  ⟪∀ x ∈ B, rd_entry0_sat_l(x,p,R) → ¬ rd_entry0_sat_l(x,q,R)⟫

set_predicate BranchRefines_d / refinesRows_m (k B R L i j x p q) in S :=
  ⟪level_sat_l(k,B,L,j,q) ∧ restrict_sat_l(k,B,R,L,i,q,x) ∧ rd_entry0_sat_l(q,p,R)⟫

set_predicate Flexible_d / flexible_m (k B R L i j) in S :=
  ⟪∀ p ∈ B, level_sat_l(k,B,L,j,p) → ∀ x ∈ B, restrict_sat_l(k,B,R,L,i,p,x) →
    (∃ q ∈ B, ∃ r ∈ B, refinesRows_sat_l(k,B,R,L,i,j,x,p,q) ∧
      refinesRows_sat_l(k,B,R,L,i,j,x,p,r) ∧ disjointRows_sat_l(B,R,q,r)) ∧
    (∀ q ∈ B, level_sat_l(k,B,L,j,q) → restrict_sat_l(k,B,R,L,i,q,x) →
      disjointRows_sat_l(B,R,p,q) → ∃ r ∈ B, level_sat_l(k,B,L,j,r) ∧
        restrict_sat_l(k,B,R,L,i,r,x) ∧ branchJoin_sat_l(B,R,p,q,r))⟫

variable {n : ℕ}

theorem disjointRows_delta (B R p q : Term n) : (disjointRows_m B R p q).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))

theorem refinesRows_delta (k B R L i j x p q : Term n) :
    (refinesRows_m k B R L i j x p q).IsDelta0 :=
  .conj (level_delta ..) <| .conj (restrict_delta ..) (rd_entry0_delta_l ..)

theorem flexible_delta (k B R L i j : Term n) : (flexible_m k B R L i j).IsDelta0 :=
  .forallMem _ <| .imp (level_delta ..) <| .forallMem _ <| .imp (restrict_delta ..) <| .conj
    (.existsMem _ <| .existsMem _ <| .conj (refinesRows_delta ..) <|
      .conj (refinesRows_delta ..) (disjointRows_delta ..)) <|
    .forallMem _ <| .imp (level_delta ..) <| .imp (restrict_delta ..) <|
    .imp (disjointRows_delta ..) <| .existsMem _ <| .conj (level_delta ..) <|
    .conj (restrict_delta ..) (branchJoin_delta ..)

abbrev Filtration.Flexible (π : Filtration S) (i j) :=
  Flexible_d (S := S) π.k π.B π.R π.L i j

abbrev Filtration.Apart (π : Filtration S) (p q) := Disjoint_d (S := S) π.B π.R p q

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
