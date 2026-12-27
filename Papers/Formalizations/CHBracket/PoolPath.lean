import Formalizations.CHBracket.GroundTestReduction
import TowerRecursion

/-!
# Countable paths with a different transition relation at each step

All paths constructed here are sets of the ambient model. The same
recursion principle will be used for the sequence of vertices.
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
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X

set_predicate Triple_d / triple_m (R n x y) in S :=
  ⟪∃ u, kpair0_sat_l(u,n,x) ∧ rd_entry0_sat_l(u,y,R)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Transition_d / transition_m (A a R F y) in S using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧
    (y ∈ A ∧ (Formula.satisfies_isEmpty_iff(i) → Formula.satisfies_extensionalEq_iff_eq(y,a))) ∧
    ∀ j x, rd_entry0_sat_l(j,x,F) →
      (Formula.satisfies_isSuccessor_iff(i,j) → Triple_d(R,j,x,y))⟫

include Z

theoremₛ path (hw : S.IsOmega w) (v : S.mem a A)
    (step : ∀ n, S.mem n w → ∀ x, S.mem x A → ∃ y, S.mem y A ∧ Triple_d (S := S) R n x y) :
    ∃ F, func F w A ∧ (∀ o, (∀ x, ¬ S.mem x o) → S.mem o w → Rd_entry_d o a F) ∧
      ∀ n m x y, S.SuccessorOf m n → Rd_entry_d n x F → Rd_entry_d m y F →
        Triple_d (S := S) R n x y := by
  let ρ := (((Definable.nilEnv A).push A).push a).push R
  let φ : BinarySchema 3 := {
    code := closedₛ transition_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F y : φ.denote ρ F y ↔ Transition_d pairs A a R F y :=
    readₛ transition_sat_l pairs Z.1 ((ρ.push F).push y) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest
  let Q i y := S.mem y A ∧ ((∀ x, ¬ S.mem x i) → y = a)
  let B j i x y := S.SuccessorOf i j → Triple_d (S := S) R j x y
  have go i F (hi : S.mem i w) (s : seq F i) (r : ∀ j x, Rd_entry_d j x F → Q j x) :
      ∃ y, Q i y ∧ ∀ j x, Rd_entry_d j x F → B j i x y := by
    by_cases p : ∃ j, S.SuccessorOf i j
    · obtain ⟨j,c⟩ := p
      obtain ⟨x,b⟩ := (s.2 j).mp c.predecessor_mem
      have oi := (hw.isOrdinal kp).mem hi
      obtain ⟨y,h,t⟩ := step j ((hw.isOrdinal kp).transitive _ hi _ c.predecessor_mem) x
        (r _ _ b).1
      refine ⟨y,⟨h,fun e => (e _ c.predecessor_mem).elim⟩,?_⟩
      intro l z e d
      obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 (oi.mem c.predecessor_mem) c d
      exact (s.1.2 _ _ _ b e) ▸ t
    exact ⟨a,⟨v,fun _ => rfl⟩,fun j _ _ k => (p ⟨j,k⟩).elim⟩
  obtain ⟨F,h,k,l⟩ := Characteristics.Towers.build Z hw (hw.isOrdinal kp) Q B φ ρ read
    (fun i s j t g _ => go i s j t g)
  refine ⟨F,⟨h.1,h.2,?_⟩,?_,fun _ _ _ _ r m n => l _ _ _ _ r.predecessor_mem m n r⟩
  · intro i u
    obtain ⟨x,t⟩ := (h.2 i).mp u
    exact ⟨x,(k _ _ t).1,t⟩
  intro o e y
  obtain ⟨u,t⟩ := (h.2 o).mp y
  exact (k _ _ t).2 e ▸ t

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
