import PredictionLimit
import EscapeRead

/-! Free digits at fresh coordinates defeat every legal prediction at the end of the initial block. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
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
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
theoremₛ long_regular (target : Target_d pairs w κ) : Long Z w κ := by
  intro X sz co
  obtain_dep ⟨a,ha,low⟩ := regular_cut Z target.1 target.2 co.1 sz
  obtain_dep ⟨i,hi,ai⟩ := co.2 a ha
  exact KP.mem_irrefl_d kp a ((target.1.1.1.mem ha).transitive i (low i hi) a ai)

theoremₛ same_prefix (ord' : ord i) (ai : M.mem α i)
    (eq : Same_d M i p q) (res : M.IsRestrictionOf pairs r p α) :
    M.IsRestrictionOf pairs r q α := by
  refine ⟨res.1,fun j s => ?_⟩
  refine (res.2 j s).trans ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
  · exact (eq j (fun e => KP.mem_irrefl_d kp i (ord'.transitive α ai i (e ▸ h.1))) s).mp h.2
  exact (eq j (fun e => KP.mem_irrefl_d kp i (ord'.transitive α ai i (e ▸ h.1))) s).mpr h.2

/-- The guards for all inputs lie below a common stage α < κ.
Above it edit a single coordinate, after choosing the input and
seeing the response. The earlier projection remains unchanged. -/
theoremₛ initial (hw : M.IsOmega w) (target : Target_d pairs w κ)
    (sys : Row_system_d pairs δ F G b) (fs : Row_system_supp_d pairs false w F)
    (hd : ent κ D F) (hv : ent κ V G) (cc : Ccc_d M pairs w D V D)
    (rows : Rows_d pairs w b P δ E) (vis : Visible_d M b t E D V U)
    (dense : Dense_set_d M D V D U) (axes : ∀ i, M.mem i κ → Axis pairs i b t P K D V)
    (co : Check_d M b o t) (top' : Top_d (M := M) P K o) (pre : Preord_d M P K)
    (book : Matrix.Free_d M w P K L) (legal : Alphabet_d M w A) :
    Resists_d M w κ b t P L D V A := by
  have row := sys.stages _ _ _ hd hv
  have O := row.order
  have ord' := target.1.1.1
  have kd := (sys.conditions.2.2 κ).mpr ⟨D,hd⟩
  intro d hd' k hk f bad block
  obtain_dep ⟨S,sub,sz,pick⟩ := options Z hw O cc block
  obtain_dep ⟨a,B,R,ha,hb,hr,incl⟩ := capture Z hw sys fs target.1.isLimitOrdinal hd hv
    (long_regular Z target) sub sz
  have link := sys.links _ _ _ _ _ _ hb hr hd hv (ord'.transitive.memberSubset ha)
  have short := early O (of_link Z link) incl pick
  obtain_dep ⟨i,hi,ai,p,hp,ip⟩ := bad a ha
  obtain_dep ⟨q,⟨hq,_,qp⟩,qu⟩ := dense.2 p hp (nz Z hp)
  obtain_dep ⟨j,B',R',C,J,W,ext,link',cw⟩ := (axes i hi).step
  obtain_dep ⟨n,hn,kn,write⟩ := digit Z ext link' cw pre row
    (sys.conditions.1.transitive.memberSubset kd) hw rows vis co top' book qu hk
  obtain_dep ⟨r,rr,res⟩ := link.restrict q hq
  obtain_dep ⟨u,hu,ur,y,my,win⟩ := short n hn kn r rr
  obtain_dep ⟨x,hx,out⟩ := (legal d hd' n hn).2 y my
  obtain_dep ⟨v,hv',vq,eq,say,_⟩ := write x hx
  have vd := ((vis v).mp hv').1
  obtain_dep ⟨s,sp⟩ := row_splice_exists_l M zf a u v
  obtain ⟨hs,sv,su⟩ := link.splice v r u s vd (same_prefix Z (ord'.mem hi) ai eq res) hu ur sp
  exact out (win i hi p hp ip s hs su
    (O.trans _ _ _ hs vd hp sv (O.trans _ _ _ vd hq hp vq qp)) x hx (says_down O vd hs sv say))

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
