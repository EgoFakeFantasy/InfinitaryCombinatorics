import EDSide
import GuardrailSettling
import EDOrder

/-! A common acceptable stem suffices for simultaneous compatibility. The longer stem works for both members of a compatible pair. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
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
variable (M : Structure.{u}) in
def Accepts (D p s : M.Domain) : Prop :=
  (∀ n y, Graph_d M p n y → Entry_d M n y s) ∧
  ∀ n y, Entry_d M n y s → Graph_d M p n y ∨ Avoid_d M D p n y

theoremₛ own (D : M.Domain) (tag : key p s v c) : Accepts M D p s :=
  ⟨fun _ _ h => (graph_iff tag).mp h, fun _ _ h => .inl ((graph_iff tag).mpr h)⟩

variable (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y) (ed : Ed_d M D P Q)
include hw ps ed

theoremₛ merge (hs : word w s) (hc : M.mem c θ)
    (sub : M.MemberSubset L P) (tiny : fin w L)
    (all : ∀ p, M.mem p L → Accepts M D p s) :
    ∃ x, M.mem x P ∧ ∀ p, M.mem p L → ent x p Q := by
  obtain_dep ⟨U,um,fu,inc⟩ := union_sides Z hw ps sub tiny
  obtain_dep ⟨m,v,hm,fn,onto⟩ := enumerate Z hw fu um
  obtain_dep ⟨x,tag⟩ := Matrix.triple Z s v c
  have hx := pack Z ps tag hs hc hm fn
  refine ⟨x,hx,?_⟩
  intro p hp
  refine (ed.2 x p).mpr ⟨hx,sub p hp,fun n y g => (graph_iff tag).mpr
    ((all p hp).1 n y g),?_,fun n y g => (all p hp).2 n y ((graph_iff tag).mp g)⟩
  intro j hj
  obtain_dep ⟨i,ij⟩ := (onto j).mp (inc p hp j hj)
  exact ⟨i,(position_iff tag).mpr ij⟩

theoremₛ join (hx : M.mem x P) (hp : M.mem p P) (tag : key x s v c)
    (ok : Accepts M D p s) : Joint_d M P Q x p := by
  obtain_dep ⟨_,_,_,_,code,hs,hc,_⟩ := unpack Z ps hx
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag code
  obtainₛ B,empty := ⟪∅[M]⟫
  obtainₛ C,ins := ⟪B ∪ {p}⟫
  obtainₛ L,add := ⟪C ∪ {x}⟫
  have cases z (hz : M.mem z L) : z = p ∨ z = x := by
    rcases (add z).mp hz with h | h
    · exact .inl (((ins z).mp h).resolve_left (empty z))
    exact .inr h
  have sub : M.MemberSubset L P := by
    intro z hz
    rcases cases z hz with rfl | rfl
    · exact hp
    exact hx
  have fl := ZF.finite_insert_l pairs zf hw
    (ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) ins) add
  obtain_dep ⟨r,hr,below⟩ := merge Z hw ps ed hs hc sub fl (by
    intro z hz
    rcases cases z hz with rfl | rfl
    · exact ok
    exact own D tag)
  exact ⟨r,hr,below x ((add x).mpr (.inr rfl)),
    below p ((add p).mpr (.inl ((ins p).mpr (.inr rfl))))⟩

omit hw in
theoremₛ fits
    (tag : key x s v c) (other : key p r u d)
    (len : func s n w) (len' : func r m w) (sub : M.MemberSubset m n)
    (joint : Joint_d M P Q x p) :
    Accepts M D p s := by
  obtain_dep ⟨q,hq,qx,qp⟩ := joint
  obtain_dep ⟨_,_,_,_,code,⟨_,_,fn⟩,_⟩ := unpack Z ps hq
  have left := ((ed.2 q x).mp qx).2.2.1
  have right := ((ed.2 q p).mp qp).2.2
  refine ⟨?_,fun i y iy => right.2.2 i y (left i y ((graph_iff tag).mpr iy))⟩
  intro i y py
  have hi := sub i (len'.input_mem_of_pairMember ((graph_iff other).mp py))
  obtain_dep ⟨z,_,iz⟩ := len.2.2 i hi
  have eq := fn.1.2 i z y
    ((graph_iff code).mp (left i z ((graph_iff tag).mpr iz)))
    ((graph_iff code).mp (right.1 i y py))
  exact eq ▸ iz

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
