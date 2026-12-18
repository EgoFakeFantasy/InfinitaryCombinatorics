import GuardrailCarry

/-! Limit step for simultaneous ultrafilter hits at arbitrary cofinality. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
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

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
variable (hw : M.IsOmega w) (sys : Row_system_d pairs δ F G b)
    (lim : M.IsLimitOrdinal α) (ha : M.mem α δ)
    (thin' : Thin_d pairs w δ X J)
    (ih : ∀ i, M.mem i α → Maintained_d pairs w b t P X K J F G i)
include hw sys lim ha thin' ih

/-- Once k is fixed only finitely many coordinates are relevant.
First bound those supports, then use the induction hypothesis once
at that bound. No simultaneous bound for all trials is needed. -/
theoremₛ carry_limit (hd : ent α D F) (hv : ent α V G) :
    Carry_d pairs w b t P X J F G α D V := by
  intro i hi B R hb hr A ax fa k hk p hp hit
  obtain_dep ⟨β,hβ,ib,bound⟩ := bounded_trial Z hw lim hi
    (sys.conditions.1.transitive.memberSubset ha) thin' hk ax fa
  obtain_dep ⟨U,S,hu,hs⟩ := prefix_rows Z sys hd hβ
  obtain ⟨seat,carry,_⟩ := ih β hβ U S hu hs
  obtain_dep ⟨q,hq,qp,all⟩ := carry i ib B R hb hr A ax fa k hk p hp hit
  have link := sys.links β α U S D V hu hs hd hv (lim.1.transitive.memberSubset hβ)
  have pu := (sys.links i β B R U S hb hr hu hs
    ((lim.1.mem hβ).transitive.memberSubset ib)).mem p hp
  refine ⟨q,link.mem q hq,(link.order _ _ hq pu).mpr qp,?_⟩
  intro y hy a tag j hj z hz az u _ slot'
  exact (before Z link seat hq (all y hy a tag) (bound y hy a tag j hj z az) hz az slot').2

/-- A finite support condition is old at a limit. Keep a single
trial through the remaining coordinates, including those absent
from the original condition. -/
theoremₛ at_limit (fs : Row_system_supp_d pairs false w F) :
    Maintained_d pairs w b t P X K J F G α := by
  intro D V hd hv
  have carry := carry_limit Z hw sys lim ha thin' ih hd hv
  refine ⟨?_,carry,?_⟩
  · intro i hi z hz
    obtain_dep ⟨j,hj,ij⟩ := lim.2.2 i hi
    obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z sys hd hj
    obtain_dep ⟨u,hu,slot'⟩ := (ih j hj B R hb hr).1 i ij z hz
    exact ⟨u,(sys.links j α B R D V hb hr hd hv
      (lim.1.transitive.memberSubset hj)).mem u hu,slot'⟩
  intro A ax fa p hp active n hn
  obtain_dep ⟨i,B,R,hi,hb,hr,pb⟩ := earlier Z hw sys fs lim hd hv hp
  have le := lim.1.transitive.memberSubset hi
  have link := sys.links i α B R D V hb hr hd hv le
  have self : M.IsRestrictionOf pairs p p i := ⟨(link.rows p pb).graph,fun j s =>
    ⟨fun h => ⟨(link.rows p pb).domain j s h,h⟩,And.right⟩⟩
  obtain_dep ⟨k,hk,nk,q,hq,qp,hit⟩ := (ih i hi B R hb hr).2.2 A ax fa p pb
    (fun y hy => project Z link le hp self (active y hy)) n hn
  obtain_dep ⟨r,hq',rq,all⟩ := carry i hi B R hb hr A ax fa k hk q hq hit
  exact ⟨k,hk,nk,r,hq',(sys.stages _ _ _ hd hv).order.trans _ _ _ hq'
    (link.mem q hq) hp rq ((link.order _ _ hq pb).mpr qp),all⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport
