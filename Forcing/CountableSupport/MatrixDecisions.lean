import MatrixTerminal

/-! Bookkeeping choices may depend on the actual names and order in the earlier iteration. -/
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

variable (M : Structure.{u}) in
set_predicate Triple_d / triple_m (x A T t) in M :=
  ⟪∃ v, kpair_sat_l(x,A,v) ∧ kpair_sat_l(v,T,t)⟫

variable (I₀ : kpair_convention_l.Interpretation M) (hE : Extensional M) in
/-- The decision is a name over exactly the row computed by its
past, with the chain condition forced at the top. -/
set_predicate Decision_d / decision_m (w b S x) in M using I₀, hE :=
  ⟪∃ i D V A T t, Formula.satisfies_isSequenceOfLength_iff(S,i) ∧
    Terminal_d(w,b,S,i,D,V) ∧ Triple_d(x,A,T,t) ∧
      Named_d(D,V,b,A,T,t) ∧ chainCheck_sat_l(D,V,b,A,T)⟫

include Z in
theoremₛ triple (A T t : M.Domain) : ∃ x, Triple_d M x A T t := by
  obtain_dep ⟨v,tag⟩ := (pairs).total T t
  obtain_dep ⟨x,key⟩ := (pairs).total A v
  exact ⟨x,v,key,tag⟩

theoremₛ triple_unique (l : Triple_d M x A T t) (r : Triple_d M x P Q o) :
    A = P ∧ T = Q ∧ t = o := by
  obtain_dep ⟨v,key,tag⟩ := l
  obtain_dep ⟨u,key',tag'⟩ := r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  exact ⟨rfl,kpair_injective_l M tag tag'⟩

theoremₛ limited_plan (ps : Plan_d M S) (rest : M.IsRestrictionOf pairs U S i) :
    Plan_d M U := by
  refine ⟨?_,fun j x y jx jy => ps.2 j x y ((rest.2 j x).mp jx).2 ((rest.2 j y).mp jy).2⟩
  intro v hv
  obtain_dep ⟨j,x,tag⟩ := rest.1 v hv
  obtain_dep ⟨u,key,hu⟩ := ((rest.2 _ _).mp ⟨v,tag,hv⟩).2
  exact ps.1 v (kpair_unique_l M Z.1 key tag ▸ hu)

theoremₛ actual_decision (hw : M.IsOmega w) (ps : Plan_d M S)
    (it : Run pairs w b δ S F G) (hd : ent i D F) (hv : ent i V G)
    (exists' : ∀ l, M.mem l i → ∃ z, ent l z S)
    (rest : M.IsRestrictionOf pairs U S i) (dec : Decision_d pairs w b U x)
    (tag : Triple_d M x A T t) :
    Named_d M D V b A T t ∧ Forces_d M D V D chainBody (ord_env_l M A T) b := by
  obtain_dep ⟨j,B,R,P,Q,r,seq,term,other,h⟩ := dec
  obtain ⟨rfl,rfl,rfl⟩ := triple_unique tag other
  have ei : i = j := by
    apply Z.1.eq_of_same_members
    intro l
    rw [seq.2.2 l]
    constructor
    · intro li
      obtain_dep ⟨z,lz⟩ := exists' l li
      exact ⟨z,(rest.2 l z).mpr ⟨li,lz⟩⟩
    exact fun ⟨z,lz⟩ => ((rest.2 l z).mp lz).1
  subst j
  obtain ⟨rfl,rfl⟩ := terminal_unique Z hw (limited_plan Z ps rest)
    (terminal_at Z hw ps it hd hv rest) term
  exact h

end Matrix
end InfinitaryCombinatorics.CountableSupport
