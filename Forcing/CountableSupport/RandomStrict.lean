import RandomComposition

/-! A first-order test for strict intervals. This is the induction predicate, including on externally ill-founded ordinals. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomPreservation RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable (hE : Extensional M) (φ : Formula 1 5) in
set_predicate Clear_d / clear_m (ρ:assign[0] w b B R N E J x m) in M using hE :=
  ⟪mstr_sat_l(B,R,B,N,m) ∧ ∃ u v j y μ,
    check_sat_l(b,w,u) ∧ check_sat_l(b,E,v) ∧ check_sat_l(b,J,j) ∧ check_sat_l(b,x,y) ∧
    ng_name_sat_l(B,N,μ) ∧
    force_at_sat_l[φ] (consₛ(y,consₛ(μ,consₛ(j,consₛ(v,consₛ(u,ρ))))),B,R,B,m)⟫

theoremₛ clear_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) :
    Clear_d (M := M) test (Definable.nilEnv b) w b B R N E J x m ↔
      Mstr_d M B R B N m ∧ Master Z w b B R N E J x m := by
  refine and_congr_right fun master => ?_
  constructor
  · rintro ⟨u,v,j,y,μ,cw,ce,cj,cx,ng,force⟩
    exact (master_iff Z enum onto row master.1 cw ce cj cx).mpr ⟨μ,ng,
      (forces_env_l Z.1 test test_closed _ _
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
          (Fin.cases rfl (fun i => Fin.elim0 i)))))) m).mp force⟩
  intro keep
  obtain_dep ⟨u,cw,_⟩ := zf_check_l M zf row.base w
  obtain_dep ⟨v,ce,_⟩ := zf_check_l M zf row.base E
  obtain_dep ⟨j,cj,_⟩ := zf_check_l M zf row.base J
  obtain_dep ⟨y,cx,_⟩ := zf_check_l M zf row.base x
  obtain_dep ⟨μ,ng,force⟩ := (master_iff Z enum onto row master.1 cw ce cj cx).mp keep
  exact ⟨u,v,j,y,μ,cw,ce,cj,cx,ng,(forces_env_l Z.1 test test_closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => Fin.elim0 i)))))) m).mpr force⟩

variable (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    (φ : Formula 1 5) (ψ : UnarySchema 4) (ζ : UnarySchema 2) in
set_predicate Strict_d / strict_m (ρ:assign[0] w b α B R D V N E J x) in M using I, hE, φ, ψ, ζ :=
  ⟪∀ m, Clear_d(ρ,w,b,B,R,N,E,J,x,m) → ∀ τ K, row_quot_sat_l(α,B,b,D,N,K) →
    name_sat_l(B,τ) → mem_force_sat_l(B,R,B,m,τ,K) → ∀ Q θ,
    RandomCode.stock_sat_l(w,D,V,Q) → Q ∈ N →
    Eligible_d(ρ,w,b,B,R,D,V,Q,N,m,τ,θ) →
    ∃ s, Clear_d(ρ,w,b,D,V,N,E,J,x,s) ∧ Formula.satisfies_isRestriction_iff(m,s,α) ∧
      row_quot_lower_sat_l(α,B,R,b,D,V,N,τ,m,s) ∧ Success_d(ρ,w,b,D,V,Q,E,J,x,w,s,θ)⟫

theoremₛ strict_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (alpha : Alphabet_d pairs w E)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M γ D V b)
    (link : Row_link_d pairs α B R D V) :
    Strict_d pairs test inList win (Definable.nilEnv b) w b α B R D V N E J x ↔
      Interval Z w b α B R D V N E J x := by
  let env := Definable.nilEnv b
  constructor
  · intro f m ms keep τ K quot name hit Q θ bank qn good
    have clear := (clear_iff Z enum onto row).mpr ⟨ms,keep⟩
    have input := (eligible_iff Z enum onto row link quot name hit env).mpr good
    obtain_dep ⟨s,h,rest,low,out⟩ := f m clear τ K quot name hit Q θ bank qn input
    obtain ⟨master,end'⟩ := (clear_iff Z enum onto fin).mp h
    exact ⟨s,master,rest,low,end',
      (success_iff Z enum onto hw alpha (fun _ h => h) fin master.1 (row_name_l link good.1) env).mp out⟩
  intro f m h τ K quot name hit Q θ bank qn input
  obtain ⟨ms,keep⟩ := (clear_iff Z enum onto row).mp h
  have good := (eligible_iff Z enum onto row link quot name hit env).mp input
  obtain_dep ⟨s,master,rest,low,end',out⟩ := f m ms keep τ K quot name hit Q θ bank qn good
  exact ⟨s,(clear_iff Z enum onto fin).mpr ⟨master,end'⟩,rest,low,
    (success_iff Z enum onto hw alpha (fun _ h => h) fin master.1 (row_name_l link good.1) env).mpr out⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
