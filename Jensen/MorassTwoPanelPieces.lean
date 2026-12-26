import MorassTwoPanelFits

/-! # A covering family of all the lifted truncations

Allow any bounded choice of codes representing all ordinary
maps. No selection principle is needed for the existence proof,
which takes every code in the fixed space with the required action.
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


set_predicate PanelPieces_d / morassTwoPanelPieces_m (D U V H R E A) in M :=
  ⟪(∀ i m, rd_entry0_sat_l(i,m,A) → ∃ f, Map_d(V,i,H,f) ∧ PanelOver_d(D,U,V,H,R,E,i,f,m)) ∧
    ∀ i f, Map_d(V,i,H,f) → ∃ m, rd_entry0_sat_l(i,m,A) ∧ PanelOver_d(D,U,V,H,R,E,i,f,m)⟫

namespace PanelLimit
variable (ctx : PanelLimit Z D N U V H L θ R E)
include ctx

theoremₛ pieces : ∃ A, PanelPieces_d D U V H R E A := by
  obtain ⟨W,K,bd⟩ := space Z E θ
  let I := pairs Z
  obtainₛ B, rows := ⟪H × K⟫ using I
  obtainₛ A, read := ⟪p ∈ B | ∃ i m f, kpair_sat_l(p,i,m) ∧
    Map_d(V,i,H,f) ∧ PanelOver_d(D,U,V,H,R,E,i,f,m)⟫
  refine ⟨A,?_,?_⟩
  · rintro i m ⟨_,h,t⟩
    obtain ⟨_,_,_,f,k,l,q⟩ := (read _).mp t
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h k
    exact ⟨f,l,q⟩
  intro i f h
  obtain ⟨m,mk,o⟩ := ctx.over_map bd h
  obtain ⟨p,q⟩ := I.total i m
  exact ⟨m,⟨p,q,(read _).mpr ⟨(rows _).mpr ⟨i,h.1,m,mk,q⟩,i,m,f,q,h,o⟩⟩,o⟩

variable (family : PanelPieces_d D U V H R E A)
include family

theoremₛ read_piece (s : Piece_d E U A θ i a x m) :
    ∃ f, PanelCut Z D N U V H L θ R E i f m a x := by
  obtain ⟨f,h,o⟩ := family.1 _ _ s.2.2.1
  obtain ⟨_,_,c,l⟩ := s.2.1
  obtain ⟨_,d⟩ := ctx.view.2.1 _ h.1 _ _ c
  obtain ⟨_,r⟩ := ctx.top.get ctx.hl h ⟨_,_,d,l⟩
  exact ⟨f,ctx,h,(o.1 _ _ r _).mp s.2.2.2.2.1.1,o⟩

theoremₛ present (h : Map_d V i H f) (t : Rd_entry_d a x f) :
    ∃ m, Piece_d E U A θ i a x m ∧ PanelCut Z D N U V H L θ R E i f m a x := by
  obtain ⟨m,r,o⟩ := family.2 _ _ h
  have c : PanelCut Z D N U V H L θ R E i f m a x := ⟨ctx,h,t,o⟩
  exact ⟨m,⟨ctx.terminal (c.edge t),ctx.early (c.edge t),r,c.embedding⟩,c⟩

theoremₛ piece_union : PieceUnion_d E U A H θ := by
  refine ⟨?_,?_,?_⟩
  · intro x xt
    obtain ⟨_,ih⟩ := ctx.lim.2.1
    obtain ⟨_,_,_,_,_,h,t,_⟩ := ctx.see_pair xt xt ih
    obtain ⟨_,m,_⟩ := ctx.present family h t
    exact ⟨_,h.1,_,_,m⟩
  · intro x xt v lab
    obtain ⟨_,_,d⟩ := ctx.cover xt ((ctx.label_iff xt).mp lab)
    obtain ⟨_,e,l⟩ := ctx.site xt d
    have q := (ctx.previous_label (ctx.former e)).mpr l
    obtain ⟨_,h,t⟩ := e
    obtain ⟨_,m,c⟩ := ctx.present family h t
    exact ⟨_,h.1,_,_,_,m,q,(c.points t q).mpr d⟩
  intro y yt x g leg
  obtain ⟨_,_,_,_,s⟩ := (ctx.leg_iff yt).mp leg
  have q := (ctx.previous_leg (ctx.former s.src.rect.right)).mpr s.src.leg
  obtain ⟨_,h,t,u⟩ := s.src.rect
  obtain ⟨_,m,c⟩ := ctx.present family h u
  exact ⟨_,h.1,_,_,_,_,m,q,(c.level (.inr q.1)).mpr t,(c.images t u q).mpr s⟩

end PanelLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
