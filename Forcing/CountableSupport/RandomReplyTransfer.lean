import RandomReplyRead
import ChartGeneric
import RandomMatching
import RandomReplyName

/-! Recovering the final generic and the prefix list simultaneously. -/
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
variable {π : M.Domain}

/-- The successful trial is first identified in the prefix extension,
where the list lives. Its graph entry survives the prefix embedding,
while every decision in the final filter is covered by the reply. -/
theoremₛ transfer (hull : Hsub_d pairs w χ I N) (alpha : Alphabet_d pairs w E)
    (bn : M.mem B N) (rn : M.mem R N)
    (row : Row_stage_d M α B R b) (fin : Row_stage_d M β D V b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (link : Row_link_d pairs α B R D V) (nt : Name_d M B T)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    (trace : Traced M N b P) (sub : M.MemberSubset Q P)
    (wire : Wire_d M α B b t D π) (key : Six_d M a w D Q E J x) (ca : Check_d M b a c)
    (ng : Ng_name_d M B N μ) (nu : Name_d M B u) (nf : Name_d M B θ)
    (master : Mstr_d M B R B N m) (app : Row_append_d M α t m s q) (hq : M.mem q D)
    (force : Forces_d M B R B replySchema.code.erase ((replyEnv c π θ A T μ u).push s) m)
    (gen : Generic_d M D V D Ω) (gq : Ω q) :
    (∀ H, M.mem H N → M.mem H Q → Misses pairs w E J x H Ω) ∧
    (let Z' := extension_l M zf D V D Ω
     ∀ e' : M.Domain → Z'.Domain, (∀ a c, Check_d M b a c → Qval_d M D V D Ω c (e' a)) →
       ∀ F', Qval_d M D V D Ω θ F' →
         ∃ n p H l, M.mem n w ∧ Ω p ∧ M.mem H Q ∧ M.mem l w ∧
           Trial M e' F' n p H l ∧ ∀ d, Ω d → Window_d pairs E J x n w l H d) := by
  obtain_dep ⟨U,g,cut,W,O,G,va,vt,over,recover⟩ :=
    recover_rows_with_cut Z row two repr fin.order nt pre gen
  have same := cut link
  subst U
  let U := fun p => M.mem p B ∧ Ω p
  obtain_dep ⟨gm,z,vs,gz⟩ := (recover q m s hq master.1 app).mp gq
  have gb := g.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l row.order zf g gb
  have ez := preserves_zfc_l row.order Z g
  have nat := ext_omega Z row g ez e all inj hull.1
  have np : Name_d M B π := by
    obtain_dep ⟨_,chart,_⟩ := id wire
    exact chart.1
  obtain_dep ⟨Y,vy⟩ := name_value_l (R := R) (z := B) (U := U) ng.1
  obtain_dep ⟨v,vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  obtain_dep ⟨f,vf⟩ := name_value_l (R := R) (z := B) (U := U) np
  obtain_dep ⟨X,vX⟩ := name_value_l (R := R) (z := B) (U := U) nf
  let η := (replyEnv (M := extension_l M zf B R B U) (e a) f X W O Y v).push z
  have sat := (forcing_closed_truth_l zf row.order g replySchema.code.erase
    replySchema.code.closed ((replyEnv c π θ A T μ u).push s) η
    (Fin.cases vs (Fin.cases vu (Fin.cases vy (Fin.cases vt (Fin.cases va
      (Fin.cases vX (Fin.cases vf (fun _ => chk a c ca))))))))).mp ⟨m,gm,force⟩
  obtain_dep ⟨_,_,_,_,_,_,key',ans⟩ := ((reply_read ez η).mp sat).2
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := six_eq (image_six e all key) key'
  have graph := wire_value Z row two repr wire g e chk all inj va vf
  obtain ⟨success,miss⟩ := outcome (F := X) (Y := Y) (f := f) (N := N) (Q := Q)
    Z ez e all inj hull.1 nat alpha gen over gz (by
      intro d hd
      constructor
      · intro gd
        obtain_dep ⟨i,hi,r,p,key,app⟩ := (repr.conditions d).mp hd
        obtain_dep ⟨gr,v,hv,gv⟩ := (recover d r p hd ((two_step_mem_l two key).mp hi).2.1.1 app).mp gd
        exact ⟨v,(graph.2 d hd v).mpr ⟨hd,r,p,gr,app,hv⟩,gv⟩
      rintro ⟨v,dv,gv⟩
      obtain_dep ⟨_,r,p,gr,app,hv⟩ := (graph.2 d hd v).mp dv
      exact (recover d r p hd (g.proper r gr).1 app).mpr ⟨gr,v,hv,gv⟩) (by
      intro H hn hq
      obtain_dep ⟨pn,J,t,jn,check,pt⟩ := trace
      obtain_dep ⟨hw,reg,lt,hh,_,_,_,_,_,model,inc,elem⟩ := hull
      exact (ng_value_l row.order zf g ng vy (e H)).mpr ((ng_ground_trace_l Z hw reg lt hh
        model.2 inc elem row.order g bn rn bn jn pn check pt gb master gm e chk (e H)).mpr
          ⟨H,hn,sub H hq,rfl⟩).1) ans
  refine ⟨miss,?_⟩
  intro Z' e' chk' X' vX'
  obtain_dep ⟨ι,pr⟩ := prefix_model Z row.order fin.order link gen
  have eq := qval_unique_l (pr.names _ θ vX) vX'
  subst X'
  obtain_dep ⟨k,p,H,l,hk,gp,hq,hl,trial,safe⟩ := success
  exact ⟨k,p,H,l,hk,gp,hq,hl,trial_up ez (preserves_zfc_l fin.order Z gen) e e' ι
    pr.injective pr.full (fixes_checks Z row pr e chk e' chk') trial,safe⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
