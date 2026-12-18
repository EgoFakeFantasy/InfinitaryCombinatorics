import MatrixLift

/-! Schedules of named forcing notions, with genuine idle coordinates. -/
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

section
variable (M : Structure.{u})

/-- A partial schedule consists of entries (i,(A,(T,t))). All
three names may depend on the earlier generic. -/
set_predicate Pick_d / pick_m (S i A T t) in M :=
  ⟪∃ x y, entry_sat_l(i,x,S) ∧ kpair_sat_l(x,A,y) ∧ kpair_sat_l(y,T,t)⟫

set_predicate Plan_d / plan_m (S) in M :=
  ⟪(∀ v ∈ S, ∃ i x A y T t, kpair_sat_l(v,i,x) ∧ kpair_sat_l(x,A,y) ∧ kpair_sat_l(y,T,t)) ∧
    ∀ i x y, entry_sat_l(i,x,S) → entry_sat_l(i,y,S) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate Live_d / live_m (S i B R b) in M :=
  ⟪∃ A T t, Pick_d(S,i,A,T,t) ∧ Named_d(B,R,b,A,T,t)⟫

/-- The recursion needs a total rule even on unrelated histories.
On a realized schedule the idle branch is taken exactly at
omitted coordinates. -/
set_predicate Branch_d / branch_m (S i B R b E I) in M :=
  ⟪(∃ A T t, Pick_d(S,i,A,T,t) ∧ Named_d(B,R,b,A,T,t) ∧ row_next_sat_l(i,B,R,b,A,T,t,E,I)) ∨
    (¬ Live_d(S,i,B,R,b) ∧ Formula.satisfies_extensionalEq_iff_eq(E,B) ∧
      Formula.satisfies_extensionalEq_iff_eq(I,R))⟫

set_predicate Advance_d / advance_m (S j F G b E I) in M :=
  ⟪∃ i B R, Formula.satisfies_isSuccessor_iff(j,i) ∧ entry_sat_l(i,B,F) ∧ entry_sat_l(i,R,G) ∧
    Branch_d(S,i,B,R,b,E,I)⟫
end

noncomputable def advance : BinarySchema 5 := {
  code := closedₛ advance_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }

noncomputable def planEnv (S : M.Domain) : Env M 1 := (Definable.nilEnv S).push S

include Z in
theoremₛ advance_iff : advance.denote (row_rule_env_l (planEnv S) j F G b) E I ↔
    Advance_d M S j F G b E I := by
  simp only [advance,schema_read]
  exact advance_sat_l M Z.1 _ _ _ _ _ _ _ _

theoremₛ pick_mono (sub : M.MemberSubset S U) (h : Pick_d M S i A T t) : Pick_d M U i A T t := by
  obtain_dep ⟨x,y,⟨v,key,hv⟩,xt,yt⟩ := h
  exact ⟨x,y,⟨v,key,sub v hv⟩,xt,yt⟩

theoremₛ pick_unique (plan : Plan_d M S)
    (h : Pick_d M S i A T t) (k : Pick_d M S i P Q r) : A = P ∧ T = Q ∧ t = r := by
  obtain_dep ⟨x,y,ix,xy,yt⟩ := h
  obtain_dep ⟨a,d,ia,ad,dr⟩ := k
  have eq := plan.2 i x a ix ia
  subst a
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy ad
  exact ⟨rfl,kpair_injective_l M yt dr⟩

include Z in
theoremₛ branch_unique (plan : Plan_d M S)
    (h : Branch_d M S i B R b E I) (k : Branch_d M S i B R b X Y) : E = X ∧ I = Y := by
  rcases h with ⟨A,T,t,p,n,s⟩ | ⟨off,rfl,rfl⟩
  · rcases k with ⟨P,Q,r,q,_,u⟩ | ⟨off,_⟩
    · obtain ⟨rfl,rfl,rfl⟩ := pick_unique plan p q
      exact row_next_unique_l M Z.1 s u
    exact (off ⟨A,T,t,p,n⟩).elim
  rcases k with ⟨P,Q,r,q,m,u⟩ | ⟨_,rfl,rfl⟩
  · exact (off ⟨P,Q,r,q,m⟩).elim
  exact ⟨rfl,rfl⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
