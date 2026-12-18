import MatrixInitial

/-! Each prefix computes exactly the order seen by the next iterand. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
set_predicate Terminal_d / terminal_m (w b S i D V) in M using I₀, hE :=
  ⟪∃ j F G, Formula.satisfies_isSuccessor_iff(j,i) ∧ run_sat_l(w,b,j,S,F,G) ∧
    entry_sat_l(i,D,F) ∧ entry_sat_l(i,V,G)⟫

theoremₛ terminal_at (hw : M.IsOmega w) (ps : Plan_d M S)
    (it : Run pairs w b δ S F G) (hd : ent i D F) (hv : ent i V G)
    (sub : M.IsRestrictionOf pairs U S i) : Terminal_d pairs w b U i D V := by
  obtainₛ j,sj := ⟪succₛ(i)⟫
  have hi := (it.1.conditions.2.2 i).mpr ⟨D,hd⟩
  have o := it.1.conditions.1
  rcases KP.ordinal_trichotomy_l kp (KP.successor_isOrdinal kp (o.mem hi) sj) o with eq | lt | gt
  · subst δ
    exact ⟨j,F,G,sj,initial_run Z hw ps sj sub it,hd,hv⟩
  · obtain_dep ⟨B,hb⟩ := (it.1.conditions.2.2 j).mp lt
    obtain_dep ⟨R,hr⟩ := (it.1.relations.2.2 j).mp lt
    obtain_dep ⟨H,K,cf,cg,run,_⟩ := row_iteration_step_l zf hw (rule Z hw ps) it hb hr
    exact ⟨j,H,K,sj,initial_run Z hw ps sj sub run,(cf.2 i D).mpr ⟨sj.predecessor_mem,hd⟩,
      (cg.2 i V).mpr ⟨sj.predecessor_mem,hv⟩⟩
  rcases (sj δ).mp gt with di | eq
  · exact (KP.mem_irrefl_d kp δ (o.transitive i hi δ di)).elim
  exact (KP.mem_irrefl_d kp i ((eq i).mp hi)).elim

theoremₛ terminal_unique (hw : M.IsOmega w) (ps : Plan_d M S)
    (l : Terminal_d pairs w b S i D V) (r : Terminal_d pairs w b S i B R) :
    D = B ∧ V = R := by
  obtain_dep ⟨j,F,G,sj,it,hd,hv⟩ := l
  obtain_dep ⟨k,H,K,sk,jt,hb,hr⟩ := r
  have eq := Z.1.eq_of_same_members j k fun x => (sj x).trans (sk x).symm
  subst k
  obtain ⟨rfl,rfl⟩ := row_iteration_unique_l zf hw (rule Z hw ps) it jt
  exact ⟨it.1.conditions.2.1.2 i D B hd hb,it.1.relations.2.1.2 i V R hv hr⟩

theoremₛ final_rows (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x b)
    (ps : Plan_d M S) (oi : ord i) : ∃ D V, Terminal_d pairs w b S i D V := by
  obtainₛ j,sj := ⟪succₛ(i)⟫
  obtain_dep ⟨F,G,it,_⟩ := build Z hw empty (KP.successor_isOrdinal kp oi sj) ps
  obtain_dep ⟨D,hd⟩ := (it.1.conditions.2.2 i).mp sj.predecessor_mem
  obtain_dep ⟨V,hv⟩ := (it.1.relations.2.2 i).mp sj.predecessor_mem
  exact ⟨D,V,j,F,G,sj,it,hd,hv⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
