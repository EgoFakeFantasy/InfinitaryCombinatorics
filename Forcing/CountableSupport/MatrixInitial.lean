import MatrixChain

/-! Changing a plan after a given prefix preserves the literal YesMetaZFC iteration up to that prefix. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

theoremₛ transfer_branch (eq : ∀ x, ent i x S ↔ ent i x U)
    (l : Branch_d M S i B R b E I) : Branch_d M U i B R b E I := by
  have pass {A T t} : Pick_d M S i A T t ↔ Pick_d M U i A T t := by
    simp only [Pick_d,eq]
  rcases l with ⟨A,T,t,p,n,next⟩ | ⟨off,rfl,rfl⟩
  · exact .inl ⟨A,T,t,pass.mp p,n,next⟩
  exact .inr ⟨fun ⟨A,T,t,p,n⟩ => off ⟨A,T,t,pass.mpr p,n⟩,rfl,rfl⟩

/-- Evaluation at the last column of i+1 looks only at choices
strictly before i. Even the set codes of the tables are unchanged. -/
theoremₛ initial_run (hw : M.IsOmega w) (ps : Plan_d M S)
    (sj : M.SuccessorOf j i) (sub : M.IsRestrictionOf pairs U S i)
    (it : Run pairs w b j S F G) : Run pairs w b j U F G := by
  obtain_dep ⟨L,his,rec'⟩ := it.2.2
  refine ⟨it.1,it.2.1,L,his,rec'.1,?_⟩
  intro a ha p ap
  obtain_dep ⟨T,tr,act⟩ := rec'.2 a ha p ap
  obtain_dep ⟨H,K,hist⟩ := row_recursive_good_l zf hw it.1.empty (rule Z hw ps)
    (rec'.restriction ha tr)
  obtain_dep ⟨D,V,tag,action,_⟩ := row_op_extend_l zf hw (rule Z hw ps) hist act
  refine ⟨T,tr,.inl ⟨a,H,K,D,V,hist,?_,tag⟩⟩
  rcases action with ⟨⟨l,sl⟩,next⟩ | lim
  · refine .inl ⟨⟨l,sl⟩,?_⟩
    rw [row_rule_env_cons_l (planEnv S) a H K b] at next
    rw [row_rule_env_cons_l (planEnv U) a H K b]
    have sys := hist.2.2.1
    obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 l).mp sl.predecessor_mem
    obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 l).mp sl.predecessor_mem
    have li : M.mem l i := by
      rcases (sj a).mp ha with ai | eq
      · exact (it.1.conditions.1.mem sj.predecessor_mem).transitive a ai l sl.predecessor_mem
      exact (eq l).mp sl.predecessor_mem
    exact (advance_iff_at Z sys sl hb hr).mpr (transfer_branch
      (fun x => ⟨fun p => (sub.2 l x).mpr ⟨li,p⟩,fun p => ((sub.2 l x).mp p).2⟩)
      ((advance_iff_at Z sys sl hb hr).mp next))
  exact .inr lim

end Matrix
end InfinitaryCombinatorics.CountableSupport
