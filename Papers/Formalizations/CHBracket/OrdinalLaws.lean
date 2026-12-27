import Formalizations.CHBracket.OrdinalPresentation

/-!
# Bounded formulas for the initial-segment operations

Restriction is characterized by its adjunction with inclusion.
Splicing is a greatest lower bound whenever the earlier condition
strengthens the restriction. All tests here are absolute for transitive
submodels containing the three tables and the length.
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

variable {κ X Y A B R Q : S.Domain}
variable {D V E F G H L i j p q r a b : S.Domain}

namespace Cuts

set_predicate Poset_d / poset_m (B R) in S :=
  ⟪(∀ p ∈ B, rd_entry0_sat_l(p,p,R)) ∧
    (∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, rd_entry0_sat_l(p,q,R) → rd_entry0_sat_l(q,r,R) →
      rd_entry0_sat_l(p,r,R)) ∧
    ∀ p ∈ B, ∀ q ∈ B, rd_entry0_sat_l(p,q,R) → rd_entry0_sat_l(q,p,R) → Formula.satisfies_extensionalEq_iff_eq(p,q)⟫

set_predicate Project_d / project_m (B R L i p a) in S :=
  ⟪a ∈ B ∧ rd_entry0_sat_l(i,a,L) ∧ rd_entry0_sat_l(p,a,R) ∧
    ∀ q ∈ B, rd_entry0_sat_l(i,q,L) → rd_entry0_sat_l(p,q,R) → rd_entry0_sat_l(a,q,R)⟫

set_predicate Meet_d / meet_m (B R p q a) in S :=
  ⟪a ∈ B ∧ rd_entry0_sat_l(a,p,R) ∧ rd_entry0_sat_l(a,q,R) ∧
    ∀ r ∈ B, rd_entry0_sat_l(r,p,R) → rd_entry0_sat_l(r,q,R) → rd_entry0_sat_l(r,a,R)⟫

set_predicate Stages_d / stages_m (κ B L) in S :=
  ⟪B ⊆ κ ∧ (∀ p ∈ B, ∃ i ∈ κ, rd_entry0_sat_l(i,p,L)) ∧
    (∀ j ∈ κ, ∀ i ∈ j, ∀ p ∈ B, rd_entry0_sat_l(i,p,L) → rd_entry0_sat_l(j,p,L)) ∧
    ∀ i ∈ κ, ∃ b ∈ κ, ∀ p ∈ B, rd_entry0_sat_l(i,p,L) → p ∈ b⟫

set_predicate Laws_d / laws_m (κ B R L) in S :=
  ⟪Poset_d(B,R) ∧ Stages_d(κ,B,L) ∧
    ∀ i ∈ κ, ∀ p ∈ B, ∃ a ∈ B, Project_d(B,R,L,i,p,a) ∧
      ∀ q ∈ B, rd_entry0_sat_l(i,q,L) → rd_entry0_sat_l(q,a,R) →
        ∃ r ∈ B, Meet_d(B,R,p,q,r) ∧ Project_d(B,R,L,i,r,q)⟫

variable {n : ℕ}

theorem poset_delta (B R : Term n) : (poset_m B R).IsDelta0 :=
  .conj (.forallMem _ (rd_entry0_delta_l ..)) <|
    .conj (.forallMem _ <| .forallMem _ <| .forallMem _ <|
      .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) <|
    .forallMem _ <| .forallMem _ <|
      .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.atom ..))

theorem project_delta (B R L i p a : Term n) : (project_m B R L i p a).IsDelta0 :=
  .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem meet_delta (B R p q a : Term n) : (meet_m B R p q a).IsDelta0 :=
  .conj (.mem ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .forallMem _ <| .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem stages_delta (k B L : Term n) : (stages_m k B L).IsDelta0 :=
  .conj (.atom ..) <| .conj (.forallMem _ <| .existsMem _ (rd_entry0_delta_l ..)) <|
    .conj (.forallMem _ <| .forallMem _ <| .forallMem _ <|
      .imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) <|
    .forallMem _ <| .existsMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.mem ..)

theorem laws_delta (k B R L : Term n) : (laws_m k B R L).IsDelta0 :=
  .conj (poset_delta ..) <| .conj (stages_delta ..) <| .forallMem _ <| .forallMem _ <|
    .existsMem _ <| .conj (project_delta ..) <| .forallMem _ <|
      .imp (rd_entry0_delta_l ..) <| .imp (rd_entry0_delta_l ..) <| .existsMem _ (.conj (meet_delta ..) (project_delta ..))

end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
