import VerticalEntry
import MatrixGrid

/-! Reductions to rectangles in a common upper forcing. -/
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
section
variable (M : Structure.{u})

/-- Every refinement of the rectangle has a common extension with x. -/
set_predicate Rect_d / rect_m (B R C J D V x p q) in M :=
  ⟪x ∈ D ∧ p ∈ B ∧ q ∈ C ∧
    ∀ r ∈ B, entry_sat_l(r,p,R) → ∀ s ∈ C, entry_sat_l(s,q,J) →
      ∃ u ∈ D, entry_sat_l(u,x,V) ∧ entry_sat_l(u,r,V) ∧ entry_sat_l(u,s,V)⟫

set_predicate Apart_d / apart_m (B R C J D V) in M :=
  ⟪∀ x ∈ D, ∃ p q, Rect_d(B,R,C,J,D,V,x,p,q)⟫
end

theoremₛ flip_rect (h : Rect_d M B R C J D V x p q) : Rect_d M C J B R D V x q p := by
  refine ⟨h.1,h.2.2.1,h.2.1,?_⟩
  intro s hs sq r hr rp
  obtain_dep ⟨u,hu,ux,ur,us⟩ := h.2.2.2 r hr rp s hs sq
  exact ⟨u,hu,ux,us,ur⟩

theoremₛ flip_apart (h : Apart_d M B R C J D V) : Apart_d M C J B R D V := by
  intro x hx
  obtain_dep ⟨p,q,rect⟩ := h x hx
  exact ⟨q,p,flip_rect rect⟩

theoremₛ cut_self (link : Row_link_d pairs i B R B' R') (hp : M.mem p B) :
    M.IsRestrictionOf pairs p p i :=
  ⟨(link.rows p hp).graph,fun a t =>
    ⟨fun h => ⟨(link.rows p hp).domain a t h,h⟩,And.right⟩⟩

/-- If only the first row is allowed to grow, splicing its new
tail onto a common prefix preserves an old rectangle. -/
theoremₛ keep_left (left : Row_link_d pairs i B R B' R')
    (high : Row_link_d pairs i D V D' V') (O : order D' V' D')
    (sub : M.MemberSubset B' D') (other : M.MemberSubset C D)
    (h : Rect_d M B R C J D V x p q) : Rect_d M B' R' C J D' V' x p q := by
  refine ⟨high.mem x h.1,left.mem p h.2.1,h.2.2.1,?_⟩
  intro r hr rp s hs sq
  obtain_dep ⟨a,ha,ar⟩ := left.restrict r hr
  have ap := left.mono r p a p hr (left.mem p h.2.1) ar (cut_self Z left h.2.1) rp
  obtain_dep ⟨u,hu,ux,ua,us⟩ := h.2.2.2 a ha ap s hs sq
  obtain_dep ⟨v,splice⟩ := row_splice_exists_l M zf i u r
  obtain ⟨hv,vr,vu⟩ := high.splice r a u v (sub r hr) ar hu ua splice
  have below y (hy : M.mem y D) (uy : ent u y V) :=
    O.trans v u y hv (high.mem u hu) (high.mem y hy) vu ((high.order u y hu hy).mpr uy)
  exact ⟨v,hv,below x h.1 ux,vr,below s (other _ hs) us⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
