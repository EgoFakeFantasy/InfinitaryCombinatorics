import MatrixPlan

/-! Horizontal recursion and decoding of actual successor rows. -/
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

/-- Omitting a coordinate changes only the ambient bound on
the domains of the conditions. All previous links still apply. -/
theoremₛ idle (sys : Row_system_d pairs j F G b) (fs : Row_system_supp_d pairs false w F)
    (succ : M.SuccessorOf j i) (hb : ent i B F) (hr : ent i R G) :
    Row_extend_d pairs false w j F G b B R := by
  have row := sys.stages i B R hb hr
  refine ⟨⟨row.order,row.base,row.top,?_⟩,?_,fs i B hb⟩
  · intro p hp
    have y := row.rows p hp
    exact ⟨y.graph,y.functional,fun k s ks => (succ k).mpr (.inl (y.domain k s ks))⟩
  intro k P Q hP hQ
  apply sys.links k i P Q B R hP hQ hb hr
  rcases (succ k).mp ((sys.conditions.2.2 k).mpr ⟨P,hP⟩) with ki | eq
  · exact (sys.conditions.1.mem succ.predecessor_mem).transitive.memberSubset ki
  exact fun x hx => (eq x).mp hx

theoremₛ advance_iff_at (sys : Row_system_d pairs j F G b)
    (succ : M.SuccessorOf j i) (hb : ent i B F) (hr : ent i R G) :
    advance.denote (row_rule_env_l (planEnv S) j F G b) E I ↔ Branch_d M S i B R b E I := by
  rw [advance_iff Z]
  refine ⟨?_,fun h => ⟨i,B,R,succ,hb,hr,h⟩⟩
  rintro ⟨k,P,Q,sk,hp,hq,h⟩
  have eq := Structure.SuccessorOf.predecessor_eq Z.1 (sys.conditions.1.mem succ.predecessor_mem) succ sk
  subst k
  have ep := sys.conditions.2.1.2 i B P hb hp
  have eq' := sys.relations.2.1.2 i R Q hr hq
  subst P Q
  exact h

theoremₛ rule (hw : M.IsOmega w) (plan : Plan_d M S) :
    Row_rule_d pairs false w advance (planEnv S) := by
  rintro j F G b sys fs ⟨i,succ⟩
  obtain_dep ⟨B,hb⟩ := (sys.conditions.2.2 i).mp succ.predecessor_mem
  obtain_dep ⟨R,hr⟩ := (sys.relations.2.2 i).mp succ.predecessor_mem
  have read {E I} := advance_iff_at Z (S := S) (E := E) (I := I) sys succ hb hr
  by_cases use : Live_d M S i B R b
  · obtain_dep ⟨A,T,t,pick,h⟩ := use
    obtain_dep ⟨_,D,V,_,_,_,_,next,step,_,_,cf,cg,support⟩ :=
      row_system_successor_l zf sys succ hb hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    have hd := (cf j D).mpr (.inr ⟨rfl,rfl⟩)
    have hv := (cg j V).mpr (.inr ⟨rfl,rfl⟩)
    have branch : Branch_d M S i B R b D V := .inl ⟨A,T,t,pick,h,step⟩
    refine ⟨D,V,read.mpr branch,
      ⟨next.stages j D V hd hv,?_,(support pairs false w hw fs) j D hd⟩,
      fun _ _ k => branch_unique Z plan (read.mp k) branch⟩
    intro k P Q hp hq
    exact next.links k j P Q D V ((cf k P).mpr (.inl hp)) ((cg k Q).mpr (.inl hq)) hd hv
      (sys.conditions.1.transitive.memberSubset ((sys.conditions.2.2 k).mpr ⟨P,hp⟩))
  have branch : Branch_d M S i B R b B R := .inr ⟨use,rfl,rfl⟩
  exact ⟨B,R,read.mpr branch,idle Z sys fs succ hb hr,
    fun _ _ k => branch_unique Z plan (read.mp k) branch⟩

/-- A genuine YesMetaZFC recursion, including its zero and direct
limit stages. In particular the table has a unique set code. -/
noncomputable def Run (I : kpair_convention_l.Interpretation M) (w b δ S F G : M.Domain) : Prop :=
  Row_iteration_d I false w b advance (planEnv S) δ F G

theoremₛ build (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b) (hd : ord δ) (plan : Plan_d M S) :
    ∃ F G, Run pairs w b δ S F G ∧ ∀ H K, Run pairs w b δ S H K → H = F ∧ K = G := by
  have r := rule Z hw plan
  obtain_dep ⟨F,G,it⟩ := row_iteration_l zf hw empty r hd
  exact ⟨F,G,it,fun _ _ h => row_iteration_unique_l zf hw r h it⟩

theoremₛ branch (hw : M.IsOmega w) (plan : Plan_d M S) (it : Run pairs w b δ S F G)
    (succ : M.SuccessorOf j i) (hb : ent i B F) (hr : ent i R G)
    (he : ent j E F) (hi : ent j I G) : Branch_d M S i B R b E I := by
  obtain_dep ⟨P,Q,cf,cg,part,action⟩ := row_iteration_step_l zf hw (rule Z hw plan) it he hi
  rcases action with ⟨_,next⟩ | lim
  · rw [row_rule_env_cons_l (planEnv S) j P Q b] at next
    exact (advance_iff_at Z part.1 succ ((cf.2 i B).mpr ⟨succ.predecessor_mem,hb⟩)
      ((cg.2 i R).mpr ⟨succ.predecessor_mem,hr⟩)).mp next
  exact (successor_not_union_l (part.1.conditions.1.mem succ.predecessor_mem) succ lim.sup).elim

end Matrix
end InfinitaryCombinatorics.CountableSupport
