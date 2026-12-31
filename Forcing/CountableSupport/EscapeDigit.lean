import EscapeEdit
import GuardrailExtract

/-! Every coordinate carrying a free letter book has densely many rows ready for arbitrary digit changes, even with later iterands depending on it. -/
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
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
section
variable (M : Structure.{u})
set_predicate Says_d / says_m (b t P L D V i n m q) in M :=
  ⟪∃ y ∈ P, Matrix.Letter_d(L,y,n,m) ∧ ∃ x ∈ D,
    Matrix.slotAt_sat_l(i,b,t,b,y,x) ∧ entry_sat_l(q,x,V)⟫

set_predicate Ready_d / ready_m (w b t P L D V U i n p) in M :=
  ⟪(∃ s, entry_sat_l(i,s,p)) ∧ ∀ m ∈ w, ∃ q ∈ U,
    entry_sat_l(q,p,V) ∧ Same_d(i,p,q) ∧ Says_d(b,t,P,L,D,V,i,n,m,q)⟫
end

variable (ext : Extension pairs i j b t P B R C J W)
    (link : Row_link_d pairs j C J D V) (O : order D V D)
    (cw : Check_d M b Q W) (pre : Preord_d M P Q)
variable (sys : Row_stage_d M α D V b) (sub : M.MemberSubset α δ)
    (hw : M.IsOmega w) (rows : Rows_d pairs w b P δ E)
    (vis : Visible_d M b t E D V U) (co : Check_d M b o t)
    (top' : Top_d (M := M) P Q o) (book : Matrix.Free_d M w P Q L)
include ext link cw pre sys sub hw rows vis co top' book

/-- Pick the input first. Every output can then be written without
changing a single entry at any other coordinate. -/
theoremₛ digit (hp : M.mem p U) (hk : M.mem k w) :
    ∃ n, M.mem n w ∧ M.mem k n ∧ ∀ m, M.mem m w → ∃ q, M.mem q U ∧
      ent q p V ∧ Same_d M i p q ∧ Says_d M b t P L D V i n m q ∧ ∃ s, ent i s q := by
  obtain ⟨hd,he,ex⟩ := (vis p).mp hp
  have pure' := ((rows p).mp he).2
  obtain_dep ⟨u,r,z,hu,rest,hr,hz,old⟩ := read_slot Z ext link co top'.1 hd pure'
  obtain_dep ⟨_,ca,_,next⟩ := ext.factor
  obtain_dep ⟨n,hn,kn,fresh⟩ := book.2 z hz k hk
  refine ⟨n,hn,kn,?_⟩
  intro m hm
  obtain_dep ⟨y,hy,yz,say⟩ := fresh m hm
  have ne : y ≠ o := by
    intro eq
    subst y
    obtain_dep ⟨l,suc,hl⟩ := hw.1.2 m hm
    obtain_dep ⟨a,ha,_,other⟩ := fresh l hl
    have clash := book.1 o top'.1 a ha n hn m hm l hl
      ⟨a,⟨ha,nz Z ha,top'.2 _ ha⟩,pre.1 _ ha⟩ say other
    exact KP.mem_irrefl_d kp m (clash.symm ▸ suc.predecessor_mem)
  obtain_dep ⟨v,hv,new⟩ := slot Z ext.row ca next hr hy
  have vu := (slot_order Z ext.row ca cw next hr hr hy hz new old).mpr
    ⟨ext.row.order.refl _ hr,yz⟩
  obtain_dep ⟨q,sp⟩ := row_splice_exists_l M zf j v p
  obtain ⟨hq,qp,qv⟩ := link.splice p u v q hd rest hv vu sp
  obtain_dep ⟨x,hx,single⟩ := slot Z ext.row ca next ext.row.base hy
  have qx := singleton_below Z ext link sys.order cw pre hy hq hv qv hr new single
  obtain_dep ⟨s,cs,orig⟩ := old
  obtain_dep ⟨a,cy,app⟩ := new
  have diff : a ≠ t := by
    intro eq
    subst a
    exact ne (check_injective_l M Z.1 (check_ind_l M zf) (KP.exists_pair kp) b y o t cy co)
  have ia := (row_splice_entry_l M sp i a).mpr
    (Or.inl ((row_append_entry_l M app _ _).mpr (Or.inr ⟨diff,rfl,rfl⟩)))
  have eq := same Z rest orig app sp
  refine ⟨q,(vis q).mpr ⟨hq,(rows q).mpr ⟨?_,pure_edit Z hw pure' (sys.rows _ hq) eq hy cy ia⟩,
    exact_edit Z ext link sys.order cw hd hu rest hr hz ⟨s,cs,orig⟩ hy ⟨a,cy,app⟩ yz sp ex eq cy ia⟩,
    qp,eq,⟨y,hy,say,x,qx.1,single,qx.2⟩,a,ia⟩
  have row := sys.rows _ hq
  exact ⟨row.graph,row.functional,fun g h gh => sub _ (row.domain g h gh)⟩

theoremₛ prepare (hp : M.mem p U) (hk : M.mem k w) :
    ∃ n, M.mem n w ∧ M.mem k n ∧ ∃ q, M.mem q U ∧ ent q p V ∧
      Ready_d M w b t P L D V U i n q := by
  obtain_dep ⟨_,_,_,start⟩ := digit Z ext link cw pre sys sub hw rows vis co top' book hp hk
  obtain_dep ⟨q,hq,qp,_,_,hit⟩ := start k hk
  obtain_dep ⟨n,hn,kn,fresh⟩ := digit Z ext link cw pre sys sub hw rows vis co top' book hq hk
  refine ⟨n,hn,kn,q,hq,qp,hit,fun m hm => ?_⟩
  obtain_dep ⟨d,hd,dq,eq,say,_⟩ := fresh m hm
  exact ⟨d,hd,dq,eq,say⟩

end Guardrail.Escape
end InfinitaryCombinatorics.CountableSupport
