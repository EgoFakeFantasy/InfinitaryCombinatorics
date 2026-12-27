import Formalizations.CHBracket.RowAmalgamation
import Formalizations.CHBracket.CutAbsolute

/-!
# Binary amalgamation as a bounded statement about a filtration

The fork at the cut is tested in the entire order. The lifting property
will consequently transfer by elementarity with just the original four
parameters, with no name-pool parameters in either ultrapower.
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

set_predicate Divides_d / divides_m (B R a b u) in S :=
  ⟪rd_entry0_sat_l(a,u,R) ∧ rd_entry0_sat_l(b,u,R) ∧
    (∀ x ∈ B, rd_entry0_sat_l(x,a,R) → ¬ rd_entry0_sat_l(x,b,R)) ∧
    (∀ x ∈ B, rd_entry0_sat_l(x,u,R) → ∃ y ∈ B, rd_entry0_sat_l(y,x,R) ∧
      (rd_entry0_sat_l(y,a,R) ∨ rd_entry0_sat_l(y,b,R)))⟫

set_predicate Guards_d / guards_m (B R a p r) in S :=
  ⟪∀ x ∈ B, rd_entry0_sat_l(x,r,R) → rd_entry0_sat_l(x,a,R) → rd_entry0_sat_l(x,p,R)⟫

set_predicate Combines_d / combines_m (k B R L) in S :=
  ⟪∀ i ∈ k, ∀ p ∈ B, ∀ q ∈ B, ∀ a ∈ B, ∀ b ∈ B, ∀ u ∈ B,
    restrict_sat_l(k,B,R,L,i,p,a) → restrict_sat_l(k,B,R,L,i,q,b) →
    level_sat_l(k,B,L,i,u) → divides_sat_l(B,R,a,b,u) →
    ∃ r ∈ B, restrict_sat_l(k,B,R,L,i,r,u) ∧ divides_sat_l(B,R,p,q,r) ∧
      guards_sat_l(B,R,a,p,r) ∧ guards_sat_l(B,R,b,q,r) ∧
      (∀ s ∈ B, ∀ x ∈ B, restrict_sat_l(k,B,R,L,i,s,x) →
        rd_entry0_sat_l(p,s,R) → rd_entry0_sat_l(q,s,R) → rd_entry0_sat_l(u,x,R) →
          rd_entry0_sat_l(r,s,R))⟫

variable {n : ℕ}

theorem divides_delta (B R a b u : Term n) : (divides_m B R a b u).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj
    (.forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..))) <|
    .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theorem guards_delta (B R a p r : Term n) : (guards_m B R a p r).IsDelta0 :=
  .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem combines_delta (k B R L : Term n) : (combines_m k B R L).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <| .forallMem _ <|
    .imp (restrict_delta ..) <| .imp (restrict_delta ..) <| .imp (level_delta ..) <|
    .imp (divides_delta ..) <| .existsMem _ <| .conj (restrict_delta ..) <|
    .conj (divides_delta ..) <| .conj (guards_delta ..) <| .conj (guards_delta ..) <|
    .forallMem _ <| .forallMem _ <| .imp (restrict_delta ..) <| .imp (rd_entry0_delta_l ..) <|
    .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
