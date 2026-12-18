import SplitSchedule
import SplitStart

/-! Successor moves of the splitting-preserving quotient thread. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

variable (hE : Extensional M) (φ : Formula 1 3) in
set_predicate Guarded_d / guarded_m (ρ:assign[0] B R N w x m) in M using hE :=
  ⟪mstr_sat_l(B,R,B,N,m) ∧ ∃ μ, ng_name_sat_l(B,N,μ) ∧
    force_at_sat_l[φ] (consₛ(μ,consₛ(x,consₛ(w,ρ))),B,R,B,m)⟫

theorem guarded_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (cw : Check_d M b ω w) (cx : Check_d M b X a) :
    Guarded_d (M := M) splitFormula (Definable.nilEnv b) B R N w a m ↔
      Mstr_d M B R B N m ∧ SplitMaster Z ω b B R N X m := by
  refine and_congr_right fun master => ?_
  rw [split_master_iff Z enum onto row master.1 cw cx]
  exact exists_congr fun μ => and_congr Iff.rfl (forces_env_l Z.1 splitFormula split_closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))) m)

/-- Use the ordinary dense name lemma for a hull dense set. For an
outside request, choose a suitable name by the two-colour reply.
Both choices use exactly the same projection and transfer argument. -/
theorem advance_guard (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem B N) (rn : M.mem R N)
    (dn : M.mem D N) (vn : M.mem V N) (nextN : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (interval : SplitInterval Z ω α B R b C S N X) (reply : Responds Z ω b B R D V N P)
    (req : SplitDemand M ω b D V N P X E)
    (state : Row_pr_state_d pairs α B R b D N y)
    {τ} (code : KPair_d M y m τ)
    (cw : Check_d M b ω w) (cx : Check_d M b X a)
    (guard : Guarded_d (M := M) splitFormula (Definable.nilEnv b) B R N w a m) :
    ∃ z s σ, Row_pr_state_d pairs β C S b D N z ∧ KPair_d M z s σ ∧
      Guarded_d (M := M) splitFormula (Definable.nilEnv b) C S N w a s ∧
      Row_pr_move_d pairs α B R b D V N β S E y z := by
  obtain_dep ⟨m',τ',Q,key,master,name,quot,hit⟩ := state
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M code key
  have keep := ((guarded_iff Z enum onto row cw cx).mp guard).2
  have link := row_link_comp_l zf O ab first last
  have choose : ∃ σ ν η, Name_d M B σ ∧ Check_d M b V ν ∧ Check_d M b E η ∧
      Mem_force_d M B R B m σ Q ∧ Mem_force_d M B R B m σ η ∧ Rel_force_d M B R B ν m σ τ := by
    rcases req with ⟨en,dense⟩ | ⟨H,hp,hn,openH,i,hi,law⟩
    · obtain_dep ⟨hw,reg,_,hh,_,_,_,_,_,model,incl,elem⟩ := hull
      exact row_dense_name_l Z hw reg.isLimitOrdinal hh model.2 incl elem bn rn dn vn en row O link
        dense master quot name hit
    apply select_move_name Z enum onto row link quot name hit
    intro U gen gm q qn active _
    obtain_dep ⟨r,nr,hr,rq,bits⟩ :=
      reply m master U gen gm X (keep U gen gm) H hp hn openH i hi q qn active
    exact ⟨r,nr,hr,rq,(law r).mpr ⟨hr.1,bits⟩⟩
  obtain_dep ⟨z,s,σ,_,st,mv,pair,good,_,_⟩ :=
    advance_selected Z hull nextN ab row next.order first last code master quot choose
      (fun s => Mstr_d M C S C N s ∧ SplitMaster Z ω b C S N X s) (by
        intro ρ K quot' name' hit'
        obtain_dep ⟨s,sc,rest,ms,low,cut⟩ := interval m master keep ρ K quot' name' hit'
        exact ⟨s,sc,rest,ms,low,ms,cut⟩)
  exact ⟨z,s,σ,st,pair,(guarded_iff Z enum onto next cw cx).mpr good,mv⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
