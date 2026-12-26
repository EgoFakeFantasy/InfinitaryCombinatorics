import MorassTwoColumnLaw

/-! # Transport of a horizontal arrow over a visible pair

The same ordinary arrow must see both endpoints. Above this
stage, all lifts through the larger endpoint act identically
on the arrow, including points outside its earlier image.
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


set_predicate Panel_d / morassTwoPanel_m (D V H x y i a b e) in M :=
  ⟪Rect_d(V,i,a,b,H,x,y) ∧ Leg_d(D,a,b,e)⟫

set_predicate Sends_d / morassTwoSends_m (U i a b e j c d f) in M :=
  ⟪∃ m, Leg_d(U,i,j,m) ∧ Level_d(m,a,c) ∧ Level_d(m,b,d) ∧ Image_d(m,a,b,e,f)⟫

namespace Panel_d

theoremₛ rect (s : Panel_d D V H x y i a b e) : Rect_d V i a b H x y := s.1

theoremₛ leg (s : Panel_d D V H x y i a b e) : Leg_d D a b e := s.2

theoremₛ idx (s : Panel_d D V H x y i a b e) : M.mem i H := s.rect.right.lt

end Panel_d

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ terminal (r : Edge_d V i a H x) : M.mem x θ := by
  obtain ⟨_,c⟩ := ctx.last
  exact ctx.top.point ctx.hl c (ctx.top.pts ctx.hl r).2

theoremₛ early (r : Edge_d V i a H x) :
    ∃ v A, Cell_d U i v A ∧ M.mem a v := by
  obtain ⟨_,h⟩ := ctx.path (ctx.terminal r)
  exact (ctx.along h).coordinate (h.hit ctx.top ctx.hl r)

theoremₛ original (r : Edge_d V i a H x) : M.mem a N := by
  obtain ⟨_,_,c,t⟩ := ctx.early r
  exact ctx.low.down (ctx.bound _ r.lt _ _ c) t

theoremₛ part (s : Edge_d V i a H x) (t : Edge_d V j c H x)
    (l : Leg_d U i j m) (v : Level_d m a c) : Embedding_d D a c m := by
  obtain ⟨_,h⟩ := ctx.path (ctx.terminal s)
  exact (ctx.along h).emb (h.hit ctx.top ctx.hl s) (h.hit ctx.top ctx.hl t) l v

theoremₛ through_eq (s : Edge_d V i a H x) (t : Edge_d V j c H x)
    (l : Leg_d U i j m) (v : Level_d m a c) (l' : Leg_d U i j n)
    (v' : Level_d n a c) : Equal_d D a m n := by
  obtain ⟨_,h⟩ := ctx.path (ctx.terminal s)
  exact (ctx.along h).agree (h.hit ctx.top ctx.hl s) (h.hit ctx.top ctx.hl t) l v l' v'

theoremₛ continue_rect (s : Rect_d V i a b H x y) (t : Rect_d V j c d H x y)
    (ij : M.mem i j) : ∃ m, Leg_d U i j m ∧ Level_d m a c ∧ Level_d m b d := by
  obtain ⟨_,_,⟨_,p,u,v⟩,q⟩ := ctx.top.rect_chain ctx.hl ij t.right.lt s
  obtain rfl := ctx.top.uniq ctx.hl q.left t.left
  obtain rfl := ctx.top.uniq ctx.hl q.right t.right
  obtain ⟨_,_,ci,_⟩ := ctx.early s.right
  obtain ⟨_,_,cj,_⟩ := ctx.early t.right
  obtain ⟨m,l,r⟩ := (ctx.view.2.2 _ t.right.lt _ ij _ _ _ _ ci cj _).mp p
  exact ⟨m,l,r.level u,r.level v⟩

theoremₛ continue_panel (s : Panel_d D V H x y i a b e)
    (r : Rect_d V j c d H x y) (ij : M.mem i j) :
    ∃ f, Panel_d D V H x y j c d f ∧ Sends_d U i a b e j c d f := by
  obtain ⟨m,l,u,v⟩ := ctx.continue_rect s.rect r ij
  obtain ⟨f,h,w,_⟩ := (ctx.part s.rect.right r.right l v).fn.image (.inl rfl) u v s.leg
  exact ⟨f,⟨r,h⟩,m,l,u,v,w⟩

theoremₛ send (s : Panel_d D V H x y i a b e) (ij : M.mem i j) (jh : M.mem j H) :
    ∃ c d f, Panel_d D V H x y j c d f ∧ Sends_d U i a b e j c d f := by
  obtain ⟨_,_,_,r⟩ := ctx.top.rect_chain ctx.hl ij jh s.rect
  exact ⟨_,_,ctx.continue_panel s r ij⟩

theoremₛ send_eq (s : Panel_d D V H x y i a b e)
    (t : Panel_d D V H x y j c d f) (u : Panel_d D V H x y j c' d' g)
    (st : Sends_d U i a b e j c d f) (su : Sends_d U i a b e j c' d' g) :
    c = c' ∧ d = d' ∧ f = g := by
  obtain rfl := ctx.top.uniq ctx.hl t.rect.left u.rect.left
  obtain rfl := ctx.top.uniq ctx.hl t.rect.right u.rect.right
  obtain ⟨_,l,h,k,p⟩ := st
  obtain ⟨_,l',h',k',q⟩ := su
  have eq := ctx.through_eq s.rect.right t.rect.right l k l' k'
  exact ⟨rfl,rfl,(ctx.part s.rect.right t.rect.right l' k').image_eq (.inl rfl)
    s.leg h' k' (eq.2.2 _ _ _ _ (.inl rfl) s.leg p) q⟩

theoremₛ send_trans (s : Panel_d D V H x y i a b e)
    (r : Rect_d V k u v H x y) (st : Sends_d U i a b e j c d f)
    (tw : Sends_d U j c d f k u v g) : Sends_d U i a b e k u v g := by
  obtain ⟨_,_,ci,bl⟩ := ctx.early s.rect.right
  obtain ⟨_,_,ck,_⟩ := ctx.early r.right
  obtain ⟨_,p,l,h,t⟩ := st
  obtain ⟨_,q,l',h',t'⟩ := tw
  obtain ⟨m,b₀,w⟩ := ((ctx.up.row r.right.lt ck).triple p.1 q.1 ci).1 _ _ p q
  have al := (ctx.up.ord s.idx ci).transitive _ bl _ s.leg.1
  exact ⟨m,b₀,w.1 _ _ _ (.inr al) l l',w.1 _ _ _ (.inr bl) h h',
    w.2.2 _ _ _ _ _ _ _ (.inr bl) s.leg l h t t'⟩

end LimitProjection

end InfinitaryCombinatorics.Jensen.MorassTwo
