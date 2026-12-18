import MatrixRectangle

/-! The active successor of a rectangle reduction. -/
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

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
include Z in
theoremₛ shrink_rect (O : order B R B) (L : order C J C) (H : order D V D)
    (sub : Complete_d M B R D V) (h : Rect_d M B R C J D V x p q)
    (hc : M.mem c B) (xc : ent x c V) : ∃ a, Rect_d M B R C J D V x a q ∧ ent a c R := by
  obtain_dep ⟨u,hu,ux,up,_⟩ := h.2.2.2 p h.2.1 (O.refl p h.2.1) q h.2.2.1 (L.refl q h.2.2.1)
  have cp : cmp D V D p c := ⟨u,⟨hu,nz Z hu,up⟩,
    H.trans u x c hu h.1 (sub.1 _ hc) ux xc⟩
  obtain_dep ⟨a,ha,ac⟩ := (sub.2.2.1 p h.2.1 c hc).mp cp
  exact ⟨a,⟨h.1,ha.1,h.2.2.1,fun r hr ra =>
    h.2.2.2 r hr (O.trans r a p hr ha.1 h.2.1 ra ha.2.2)⟩,ac⟩

/-- With a shared iterand, decide the suffix of an upper condition
to an entry in the common carrier name. Its guard belongs to the
smaller prefix. Put that same entry on the first side of a rectangle. -/
theoremₛ append_rect (lo : Row_stage_d M i B R b) (hi : Row_stage_d M i D V b)
    (L : order C J C) (O : order D' V' D')
    (sub : Complete_d M B R D V) (other : M.MemberSubset C D)
    (big : Complete_d M B' R' D' V') (left : Row_link_d pairs i B R B' R')
    (high : Row_link_d pairs i D V D' V')
    (law : Row_next_d M i B R b A T t B' R') (named : Named_d M D V b A T t)
    (next : Row_next_d M i D V b A T t D' V')
    (h : Apart_d M B R C J D V) : Apart_d M B' R' C J D' V' := by
  intro x hx
  obtain_dep ⟨y,s,c,hy,key,yc,simple⟩ := decide_entry Z hi named next hx
  have cb : M.mem c B := by
    obtain_dep ⟨_,_,_,_,step,_⟩ := law
    exact (root_entry step key).2
  obtain_dep ⟨p,q,rect⟩ := h y hy
  obtain_dep ⟨a,red,ac⟩ := shrink_rect Z lo.order L hi.order sub rect cb yc
  obtain_dep ⟨d,tag⟩ := pairs.total a s
  obtain_dep ⟨z,app⟩ := row_append_exists_l M kp i t a s
  have za : M.IsRestrictionOf pairs a z i :=
    ⟨(lo.rows _ red.2.1).graph,row_append_prefix_l (KP.mem_irrefl_d kp i) (lo.rows _ red.2.1) app⟩
  have hz := entry_row Z lo law key red.2.1 ac tag (y := z) ⟨a,s,tag,app⟩
  refine ⟨z,q,hx,hz,red.2.2.1,?_⟩
  intro r hr rz v hv vq
  obtain_dep ⟨k,hk,kr⟩ := left.restrict r hr
  have ka := left.mono r z k a hr hz kr za rz
  obtain_dep ⟨u,hu,uy,uk,uv⟩ := red.2.2.2 k hk ka v hv vq
  obtain_dep ⟨e,f,ue,⟨j,w,we,af⟩,hf,fx⟩ := simple u hu uy
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ue we
  obtain_dep ⟨g,splice⟩ := row_splice_exists_l M zf i u r
  obtain ⟨hg,gr,gu⟩ := high.splice r k u g (big.1 _ hr) kr hu uk splice
  have ua := hi.order.trans u k a hu (sub.1 _ hk) (sub.1 _ red.2.1) uk
    ((sub.2.1 _ hk _ red.2.1).mpr ka)
  have gz := O.trans g r z hg (big.1 _ hr) (big.1 _ hz) gr
    ((big.2.1 _ hr _ hz).mpr rz)
  have gf := high.splice_glb z a u f g (big.1 _ hz) za hu ua
    (row_append_splice_l Z.1 (KP.mem_irrefl_d kp i) (lo.rows _ red.2.1) app af) hg gz gu
  exact ⟨g,hg,O.trans _ _ _ hg hf hx gf fx,gr,
    O.trans _ _ _ hg (high.mem _ hu) (high.mem _ (other _ hv)) gu
      ((high.order _ _ hu (other _ hv)).mpr uv)⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
