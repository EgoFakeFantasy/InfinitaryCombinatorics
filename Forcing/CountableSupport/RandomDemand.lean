import RandomFront

/-! A single internal schedule handles dense sets and name tables. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D

variable (M : Structure.{u}) in
set_predicate Demand_d / demand_m (A T Q σ i Y H) in M :=
  ⟪(∀ X, Miller.task_sat_l(A,T,σ,i,X) → Formula.satisfies_extensionalEq_iff_eq(X,Y)) ∧
    ∀ K ∈ Q, entry_sat_l(K,i,σ) → Formula.satisfies_extensionalEq_iff_eq(K,H)⟫

theoremₛ demand (trees : Trees M w S A T B) (an : M.mem A N)
    (inj : M.IsSetInjectionFromTo pairs σ N w) (hn : M.mem H N) (hq : M.mem H Q)
    (i : M.Domain) : ∃ Y K, M.mem Y N ∧ Dense_set_d M A T A Y ∧ M.mem K N ∧
      M.mem K Q ∧ Demand_d M A T Q σ i Y K := by
  have first : ∃ Y, M.mem Y N ∧ Dense_set_d M A T A Y ∧
      ∀ X, Miller.Task_d M A T σ i X → X = Y := by
    by_cases some : ∃ X, Miller.Task_d M A T σ i X
    · obtain_dep ⟨Y,yi,d⟩ := some
      exact ⟨Y,inj.1.input_mem_of_pairMember yi,d,fun X task => inj.2 X Y i task.1 yi⟩
    exact ⟨A,an,full Z trees,fun X task => (some ⟨X,task⟩).elim⟩
  obtain_dep ⟨Y,yn,d,all⟩ := first
  by_cases some : ∃ K, M.mem K Q ∧ ent K i σ
  · obtain_dep ⟨K,mem,ki⟩ := some
    exact ⟨Y,K,yn,d,inj.1.input_mem_of_pairMember ki,mem,all,fun L _ li => inj.2 L K i li ki⟩
  exact ⟨Y,H,yn,d,hn,hq,all,fun K e ki => (some ⟨K,e,ki⟩).elim⟩

section
variable (J : kpair_convention_l.Interpretation M)

/-- The old label and the index witnessing this transition are
remembered existentially. The limit argument will use transitivity. -/
set_predicate Follows_d / follows_m (w S A B Y H F y) in M using J :=
  ⟪∃ z ∈ F, ∃ i U, H ∈ U ∧ jump_sat_l(w,S,A,B,Y,U,z,i,y)⟫

set_predicate Install_d / install_m (w S A B Y H F I a g) in M using J :=
  ⟪∃ y ∈ I, kpair_sat_l(y,a,g) ∧ Follows_d(w,S,A,B,Y,H,F,y)⟫

set_predicate Move_d / move_m (w S A T B R Q V o σ i F G) in M using J :=
  ⟪∃ L K Y H, Formula.satisfies_isFunctionFromTo_iff(F,L,V) ∧
    Formula.satisfies_isFunctionFromTo_iff(G,K,V) ∧ Miller.advance_sat_l(w,B,R,o,i,L,K) ∧
    demand_sat_l(A,T,Q,σ,i,Y,H) ∧ ∀ y ∈ G, Follows_d(w,S,A,B,Y,H,F,y)⟫

end

end RandomTree
end InfinitaryCombinatorics.CountableSupport
