import MorassTwoPanels
import MorassTwoColumnLabels

/-! # Horizontal ancestors before the point orders have been ranked

Represent the two columns at the same stage and use an actual lower
arrow there. Refining the rectangle preserves this reading. The source
column is determined by the target even if the direct limits have not
yet been shown to be well ordered.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate PanelRead_d / morassTwoPanelRead_m (i e r s) in M :=
  ⟪∃ u v, rd_entry0_sat_l(i,u,r) ∧ rd_entry0_sat_l(u,v,e) ∧ rd_entry0_sat_l(i,v,s)⟫

set_predicate ColumnAncestor_d / morassTwoColumnAncestor_m (D V H x y r s) in M :=
  ⟪∃ i a b e, Panel_d(D,V,H,x,y,i,a,b,e) ∧ PanelRead_d(i,e,r,s)⟫

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ transfer_read (ap : Ancestors_d V H x p) (aq : Ancestors_d V H y q)
    (cr : Column_d D U p r) (cs : Column_d D U q s)
    (one : Panel_d D V H x y i a b e) (two : Panel_d D V H x y j c d f)
    (step : Sends_d U i a b e j c d f) (h : PanelRead_d i e r s) : PanelRead_d j f r s := by
  obtain ⟨m,l,ac,bd,im⟩ := step
  obtain ⟨u,v,iu,uv,iv⟩ := h
  have emb := ctx.part one.rect.right two.rect.right l bd
  obtain ⟨ul,vl⟩ := ctx.low.bounds (ctx.original one.rect.right) one.leg uv
  obtain ⟨_,_,uz,_⟩ := emb.fn.point (.inr one.leg.1) ac ul
  obtain ⟨_,_,vw,_⟩ := emb.fn.point (.inl rfl) bd vl
  refine ⟨_,_,(cr.read iu).mpr ((ctx.along ap).after ?_),
    emb.2.2.2 _ _ _ _ _ _ _ _ (.inl rfl) one.leg uv im uz vw,
    (cs.read iv).mpr ((ctx.along aq).after ?_)⟩
  · exact ⟨_,_,m,ap.hit ctx.top ctx.hl one.rect.left,ap.hit ctx.top ctx.hl two.rect.left,l,ac,ul,uz⟩
  exact ⟨_,_,m,aq.hit ctx.top ctx.hl one.rect.right,aq.hit ctx.top ctx.hl two.rect.right,l,bd,vl,vw⟩

theoremₛ across_unique (ap : Ancestors_d V H x p) (aq : Ancestors_d V H y q)
    (cr : Column_d D U p r) (ct : Column_d D U p t) (cs : Column_d D U q s)
    (a₀ : ColumnAncestor_d D V H x y r s) (b₀ : ColumnAncestor_d D V H x y t s) : r = t := by
  obtain ⟨_,_,_,_,a,h⟩ := a₀
  obtain ⟨_,_,_,_,b,g'⟩ := b₀
  obtain ⟨_,jh,k,l⟩ := higher Z ctx.lim a.idx b.idx
  obtain ⟨_,_,_,aa,z₁⟩ := ctx.send a k jh
  obtain ⟨_,_,_,bb,z₂⟩ := ctx.send b l jh
  obtain rfl := ctx.top.uniq ctx.hl aa.rect.left bb.rect.left
  obtain rfl := ctx.top.uniq ctx.hl aa.rect.right bb.rect.right
  obtain ⟨_,_,u,m,v⟩ := ctx.transfer_read ap aq cr cs a aa z₁ h
  obtain ⟨_,_,w,n,v'⟩ := ctx.transfer_read ap aq ct cs b bb z₂ g'
  obtain rfl := (ctx.along aq).value cs v v'
  obtain rfl := (ctx.low.agree (ctx.original aa.rect.right) aa.leg bb.leg m n).1
  exact cr.ext Z ct u w

theoremₛ column_ancestor (ap : Ancestors_d V H x p) (aq : Ancestors_d V H y q)
    (cs : Column_d D U q s) (xy : M.mem x y) :
    ∃ r, Column_d D U p r ∧ ColumnAncestor_d D V H x y r s := by
  obtain ⟨_,_,iv⟩ := cs.2.1
  obtain ⟨_,ib,_⟩ := cs.site iv
  obtain ⟨_,_,c,yl⟩ := (ctx.top.pts ctx.hl (aq.2 _ _ ib)).2
  have xl : Pt_d V H x := ⟨_,_,c,(ctx.top.row ctx.hl c).1.transitive _ yl _ xy⟩
  obtain ⟨_,ij,_,_,rect⟩ := Ancestors_d.common ctx.top ctx.hl ctx.lim (aq.1.idx ib)
    xl ⟨_,_,c,yl⟩
  obtain ⟨_,jv⟩ := (ctx.along aq).later cs iv ij rect.right.lt
  obtain ⟨_,e,vl⟩ := cs.site jv
  obtain rfl := ctx.top.uniq ctx.hl (aq.2 _ _ e) rect.right
  have bn := ctx.original rect.right
  obtain ⟨_,_,leg,uv⟩ := ctx.low.reaches bn _ ((ctx.top.rect_le ctx.hl rect).mpr xy) _ vl
  obtain ⟨_,cr,ju⟩ := (ctx.along ap).column
    ⟨_,ap.hit ctx.top ctx.hl rect.left,(ctx.low.bounds bn leg uv).1⟩
  exact ⟨_,cr,_,_,_,_,⟨rect,leg⟩,_,_,ju,uv,jv⟩

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
