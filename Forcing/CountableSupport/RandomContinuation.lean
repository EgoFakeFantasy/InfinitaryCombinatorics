import RandomCarry
import RandomTrialTrace

/-! Selecting the continuation by the maximum principle in the intermediate row. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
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
/-- A single name works simultaneously for arbitrary generics
through the middle master. The dense request and the new test U
are chosen before the master is extended. -/
theoremₛ continuation (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs w χ I N) (wn : M.mem w N) (alpha : Alphabet_d pairs w E)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D)
    (hm : M.mem m B) (ms : M.IsRestrictionOf pairs m s α)
    (name : Name_d M B τ) (valid : Valid Z w b B R D V Q N m τ θ)
    (bank : Stock_d M w D V Q)
    (tr : Transport Z w b J N β C S D V Q U i Y f)
    (mapF : Reindexed Z w b B R N f m θ ψ)
    (trace : TrialTrace Z w b C S D N)
    (master : Mstr_d M C S C N s) (good : Succeeds Z w b C S P E J x w s ψ)
    (quot : Row_quot_d pairs β C b D N K) (hit : Mem_force_d M C S C s τ K) (env : Env M 0) :
    ∃ ξ, Record_d (M := M) carry env w b C S D V Q N E J x i Y U s τ θ ξ := by
  obtain_dep ⟨a,ka⟩ := six Z w C D V Q N
  obtain_dep ⟨c,kc⟩ := six Z E J x i Y U
  obtain_dep ⟨u,ca,nu,_⟩ := zf_check_l M zf next.base a
  obtain_dep ⟨v,cc,nv,_⟩ := zf_check_l M zf next.base c
  obtain_dep ⟨g,gn⟩ := gname_exists_l zf next.base
  obtain_dep ⟨μ,ng⟩ := ng_name_exists_l M zf C N
  let ρ := (((((env.push u).push v).push g).push μ).push τ).push θ
  have names : ∀ j, Name_d M C (ρ.bound j) :=
    Fin.cases (row_name_l first valid.1) (Fin.cases (row_name_l first name) (Fin.cases ng.1
      (Fin.cases gn.1 (Fin.cases nv (Fin.cases nu (fun j => Fin.elim0 j))))))
  obtain_dep ⟨ξ,nt,forced⟩ := select_at Z enum onto next master.1 carry ρ names (by
    intro A gen gs η val
    obtain_dep ⟨e,chk,all,inj⟩ := check_map_l next.order zf gen
      (gen.upward s b gs next.base (next.top s master.1))
    have ez := preserves_zfc_l next.order Z gen
    obtain_dep ⟨r,_,hr,vr⟩ := read_quotient Z next last quot (row_name_l first name) hit gen gs e chk
    obtain_dep ⟨F,ok⟩ := continue_at Z hull wn row next first O hm ms name valid bank tr mapF trace
      master good gen gs ez e chk vr hr.1 (val 0)
    have ea : η.bound 5 = e a := qval_unique_l (val 5) (chk a u ca)
    have ec : η.bound 4 = e c := qval_unique_l (val 4) (chk c v cc)
    have er : η.bound 1 = e r := qval_unique_l (val 1) vr
    refine ⟨F,(carry_law ez η F).mpr ?_⟩
    rw [ea,ec,er]
    exact (carry_iff Z hull.1 alpha ka kc next gen ez e all inj
      (gname_value_l zf next.order gen gn (val 3) e chk)
      (ng_value_l next.order zf gen ng (val 2)) (η.bound 0) F).mpr ok)
  refine ⟨ξ,nt,a,c,u,v,g,μ,ka,kc,ca,cc,gn,ng,?_⟩
  exact (forces_env_l Z.1 _ carry.code.closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))))))) s).mp forced

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
