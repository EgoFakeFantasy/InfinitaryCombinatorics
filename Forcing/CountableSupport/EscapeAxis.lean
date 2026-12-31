import GuardrailProject
import GuardrailPool

/-! At a checked coordinate the restriction of a pure row has an actual label, possibly the omitted top. The splice is a greatest lower bound. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Escape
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
open FilterZF
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
variable (ext : Extension pairs i j b t P B R C J W)
    (link : Row_link_d pairs j C J D V) (O : order D V D)
    (cw : Check_d M b Q W) (pre : Preord_d M P Q)
include ext link

theoremₛ read_slot (co : Check_d M b o t) (ho : M.mem o P)
    (hp : M.mem p D) (pure' : Pure_d pairs w b P p) :
    ∃ u r z, M.mem u C ∧ M.IsRestrictionOf pairs u p j ∧ M.mem r B ∧ M.mem z P ∧
      Matrix.Slot_d M i b t r z u := by
  obtain_dep ⟨u,hu,rest⟩ := link.restrict p hp
  obtain_dep ⟨_,_,_,_,_,_,_,step,repr⟩ := ext.factor
  obtain_dep ⟨d,hd,r,s,tag,app⟩ := (repr.conditions u).mp hu
  have hr := ((two_step_mem_l step tag).mp hd).2.1.1
  refine ⟨u,r,?_⟩
  by_cases eq : s = t
  · subst s
    exact ⟨o,hu,rest,hr,ho,t,co,app⟩
  have edge := ((rest.2 i s).mp ((row_append_entry_l M app i s).mpr (Or.inr ⟨eq,rfl,rfl⟩))).2
  obtain_dep ⟨z,hz,cs⟩ := label Z pure' edge
  exact ⟨z,hu,rest,hr,hz,s,cs,app⟩

include cw pre O in
theoremₛ singleton_below (hz : M.mem z P) (hp : M.mem p D) (hu : M.mem u C)
    (pu : ent p u V) (hr : M.mem r B) (tag : Matrix.Slot_d M i b t r z u)
    (single : Matrix.Slot_d M i b t b z x) : M.mem x D ∧ ent p x V := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  have hx := slot_mem Z ext.row ca next ext.row.base hz single
  have ux := (slot_order Z ext.row ca cw next hr ext.row.base hz hz tag single).mpr
    ⟨ext.row.top _ hr,pre.1 _ hz⟩
  exact ⟨link.mem _ hx,O.trans _ _ _ hp (link.mem _ hu) (link.mem _ hx) pu
    ((link.order _ _ hu hx).mpr ux)⟩

include O in
theoremₛ splice_bound (hp : M.mem p D) (hu : M.mem u C)
    (rest : M.IsRestrictionOf pairs u p j) (hr : M.mem r B)
    (old : Matrix.Slot_d M i b t r z u)
    (hz : M.mem y P) (new : Matrix.Slot_d M i b t r y v)
    (hq : M.mem q D) (qp : ent q p V)
    (one : ∀ x, M.mem x D → Matrix.Slot_d M i b t b y x → ent q x V) : ent q v V := by
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  obtain_dep ⟨a,ha,qa⟩ := link.restrict q hq
  obtain_dep ⟨s,cs,old'⟩ := old
  obtain_dep ⟨l,cl,app⟩ := new
  obtain_dep ⟨x,single⟩ := row_append_exists_l M kp i t b l
  have hx := slot_mem Z ext.row ca next ext.row.base hz (show Matrix.Slot_d M i b t b y x from
    ⟨l,cl,single⟩)
  have bot := ext.row.rows b ext.row.base
  have xb : M.IsRestrictionOf pairs b x i :=
    ⟨bot.graph,row_append_prefix_l (KP.mem_irrefl_d kp i) bot single⟩
  have xx : M.IsRestrictionOf pairs x x j :=
    ⟨(link.rows _ hx).graph,fun l d => ⟨fun e => ⟨(link.rows _ hx).domain l d e,e⟩,And.right⟩⟩
  have ax := link.mono q x a x hq (link.mem _ hx) qa xx (one x (link.mem _ hx) ⟨l,cl,single⟩)
  have au := link.mono q p a u hq hp qa rest qp
  have ur := ext.link.below u r hu ⟨(ext.row.rows _ hr).graph,
    row_append_prefix_l (KP.mem_irrefl_d kp i) (ext.row.rows _ hr) old'⟩
  have ar := ext.ran.order.trans _ _ _ ha hu (ext.link.mem _ hr) au ur
  have av := ext.link.splice_glb x b r v a hx xb hr (ext.row.top _ hr)
    (row_append_splice_l Z.1 (KP.mem_irrefl_d kp i) bot single app) ha ax ar
  have hv := slot_mem Z ext.row ca next hr hz (show Matrix.Slot_d M i b t r y v from ⟨l,cl,app⟩)
  exact O.trans _ _ _ hq (link.mem _ ha) (link.mem _ hv) (link.below q a hq qa)
    ((link.order _ _ ha hv).mpr av)

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
