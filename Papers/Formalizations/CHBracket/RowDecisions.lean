import Formalizations.CHBracket.RowCardinality

/-!
# Sets of possible values under the κ-chain condition

Work below a condition excluding contradictory decisions for a graph.
Choosing one condition per possible value injects each fiber of the
decision relation into an antichain. Different fibers need not share a
fixed cardinal bound.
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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Chain_d / chain_m (κ B R) in S using I :=
  ⟪∀ A, antichain_sat_l(B,R,B,A) → smallSet_sat_l(κ,A)⟫

set_predicate Conflict_d / conflict_m (B R b f p) in S :=
  ⟪∃ x y z, ¬ Formula.satisfies_extensionalEq_iff_eq(y,z) ∧ value_sat_l(B,R,B,b,f,p,x,y) ∧ value_sat_l(B,R,B,b,f,p,x,z)⟫

set_predicate Decision_d / decision_m (B R b f p x y q) in S :=
  ⟪YesMetaZFC.Model.Forcing.Internal.below_sat_l(B,R,B,q,p) ∧ value_sat_l(B,R,B,b,f,q,x,y)⟫

set_predicate Choices_d / choices_m (B R b f p Y x A) in S :=
  ⟪∀ y, y ∈ A ↔ y ∈ Y ∧ ∃ q, Decision_d(B,R,b,f,p,x,y,q)⟫

variable {b f p x : S.Domain}
include Z

theoremₛ fiber_small (O : Cond_order_d S B R B) (chain : Chain_d pairs κ B R)
    (hp : S.mem p B) (no : Neg_d S B R B (Conflict_d (S := S) B R b f) p)
    (d : Choices_d (S := S) B R b f p Y x A) : SmallSet_d pairs κ A := by
  let ρ := ((((((Definable.nilEnv B).push B).push R).push b).push f).push p).push x
  let φ : BinarySchema 6 := {
    code := closedₛ decision_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read y q : φ.denote ρ y q ↔ Decision_d (S := S) B R b f p x y q :=
    readₛ decision_sat_l Z.1 ((ρ.push y).push q) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := B) (by
    intro y hy
    obtain ⟨_,q,h⟩ := (d y).mp hy
    exact ⟨q,h.1.1,(read _ _).mpr h⟩)
  have hit {y q} (u : Entry_d S y q g) := (read y q).mp (law y q u)
  have same {y v q r} (a : Entry_d S y q g) (c : Entry_d S v r g)
      (cmp : Cmp_d S B R B q r) : y = v := by
    by_contra ne
    obtain ⟨u,uq,ur⟩ := cmp
    obtain ⟨qp,s⟩ := hit a
    obtain ⟨rp,t⟩ := hit c
    exact no u (below_trans_l O hp uq qp)
      ⟨x,y,v,ne,value_lower_l O b f x y q u qp.1 uq s,
        value_lower_l O b f x v r u rp.1 ⟨uq.1,uq.2.1,ur⟩ t⟩
  obtain ⟨D,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have anti : Antichain_d S B R B D := by
    constructor
    · intro q hq
      obtain ⟨y,a⟩ := (ran q).mp hq
      exact ⟨(hit a).1.1,(hit a).1.2.1⟩
    · intro q r hq hr cmp
      obtain ⟨y,a⟩ := (ran q).mp hq
      obtain ⟨v,c⟩ := (ran r).mp hr
      have eq := same a c cmp
      subst v
      exact fn.1.2 y q r a c
  refine SmallSet_d.mono Z (chain D anti) ⟨g,⟨fn.1,fn.2.1,?_⟩,?_⟩
  · intro y hy
    obtain ⟨q,_,a⟩ := fn.2.2 y hy
    exact ⟨q,(ran q).mpr ⟨y,a⟩,a⟩
  · intro y v q a c
    have t := (hit a).1
    exact same a c ⟨q,below_refl_l O t.1 t.2.1,O.refl q t.1⟩


theoremₛ decision_union (O : Cond_order_d S B R B) (lt : Inaccessible_d pairs κ)
    (chain : Chain_d pairs κ B R) (hp : S.mem p B)
    (no : Neg_d S B R B (Conflict_d (S := S) B R b f) p)
    (small : SmallSet_d pairs κ X) (Y : S.Domain) :
    ∃ H, S.MemberSubset H Y ∧ SmallSet_d pairs κ H ∧
      ∀ x y q, S.mem x X → S.mem y Y → Decision_d (S := S) B R b f p x y q → S.mem y H := by
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet zf Y
  let ρ := ((((((Definable.nilEnv B).push B).push R).push b).push f).push p).push Y
  let φ : BinarySchema 6 := {
    code := closedₛ choices_m (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i A : φ.denote ρ i A ↔ Choices_d (S := S) B R b f p Y i A :=
    readₛ choices_sat_l Z.1 ((ρ.push i).push A) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := Q) (by
    intro i _
    obtainₛ A, u := ⟪y ∈ Y | ∃ q, decision_sat_l(B,R,b,f,p,i,y,q)⟫
    exact ⟨A,(pow A).mpr (fun _ h => ((u _).mp h).1),(read i A).mpr u⟩)
  obtain ⟨D,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain ⟨H,un⟩ := KP.exists_union kp D
  have d := SmallSet_d.image Z lt.2.1.1.1 small fn.1 fn.2.1 ran
  refine ⟨H,?_,SmallSet_d.union Z lt d un ?_,?_⟩
  · intro y hy
    obtain ⟨A,a,u⟩ := (un y).mp hy
    obtain ⟨i,t⟩ := (ran A).mp a
    exact (pow A).mp (fn.output_mem_of_pairMember t) y u
  · intro A a
    obtain ⟨i,t⟩ := (ran A).mp a
    exact fiber_small Z O chain hp no ((read i A).mp (law i A t))
  · intro i y q hi hy qy
    obtain ⟨A,_,a⟩ := fn.2.2 i hi
    exact (un y).mpr ⟨A,(ran A).mpr ⟨i,a⟩,(((read i A).mp (law i A a)) y).mpr ⟨hy,q,qy⟩⟩

end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
