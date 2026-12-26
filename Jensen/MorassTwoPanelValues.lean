import MorassTwoRankedLimit

/-! # Taking values at a common representative stage

An old arrow first gives values on represented points. Move it
past the stage of any further representative to define a value
on the whole source row.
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


set_predicate PanelValue_d / morassTwoPanelValue_m (R x y i e u v) in M :=
  ⟪∃ p q, AtRow_d(R,x,i,p,u) ∧ rd_entry0_sat_l(p,q,e) ∧ AtRow_d(R,y,i,q,v)⟫

set_predicate FromPanel_d / morassTwoFromPanel_m (D U V H R x y i a b e u v) in M :=
  ⟪∃ j c d f, Panel_d(D,V,H,x,y,j,c,d,f) ∧ Sends_d(U,i,a,b,e,j,c,d,f) ∧
    PanelValue_d(R,x,y,j,f,u,v)⟫

theoremₛ Sends_d.lt (s : Sends_d U i a b e j c d f) : M.mem i j := by
  obtain ⟨_,h,_⟩ := s
  exact h.1

namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ move_value (s : Panel_d D V H x y i a b e)
    (t : Panel_d D V H x y j c d f) (st : Sends_d U i a b e j c d f)
    (v₀ : PanelValue_d R x y i e u v) : PanelValue_d R x y j f u v := by
  obtain ⟨m,l,h,k,r⟩ := st
  obtain ⟨p,q,sp,pq,tq⟩ := v₀
  have em := ctx.part s.rect.right t.rect.right l k
  obtain ⟨_,_,r₁,_⟩ := em.fn.point (.inr s.leg.1) h (ctx.source s.rect.left sp)
  obtain ⟨_,_,r₂,_⟩ := em.fn.point (.inl rfl) k (ctx.source s.rect.right tq)
  exact ⟨_,_,ctx.follow s.rect.left t.rect.left l h sp r₁,
    em.2.2.2 _ _ _ _ _ _ _ _ (.inl rfl) s.leg pq r r₁ r₂,
    ctx.follow s.rect.right t.rect.right l k tq r₂⟩

theoremₛ from_value (s : Panel_d D V H x y i a b e)
    (h : PanelValue_d R x y i e u v) : FromPanel_d D U V H R x y i a b e u v := by
  obtain ⟨j,jh,ij⟩ := ctx.lim.2.2 _ s.idx
  obtain ⟨_,_,_,t,m⟩ := ctx.send s ij jh
  exact ⟨j,_,_,_,t,m,ctx.move_value s t m h⟩

theoremₛ use_value (s : Panel_d D V H x y i a b e) (h : AtRow_d R x i p u) :
    ∃ v, PanelValue_d R x y i e u v := by
  have bn := ctx.original s.rect.right
  obtain ⟨_,r⟩ := ctx.low.get bn s.leg (ctx.source s.rect.left h)
  obtain ⟨_,t⟩ := ctx.point s.rect.right (ctx.low.bounds bn s.leg r).2
  exact ⟨_,_,_,h,r,t⟩

theoremₛ total (s : Panel_d D V H x y i a b e) (h : Label_d R x u) :
    ∃ v, FromPanel_d D U V H R x y i a b e u v := by
  have xθ := ctx.terminal s.rect.left
  obtain ⟨j,p,t⟩ := ctx.cover xθ h
  obtain ⟨_,r,_⟩ := ctx.site xθ t
  obtain ⟨_,kh,ik,jk⟩ := higher Z ctx.lim s.idx r.lt
  obtain ⟨_,_,_,q,m⟩ := ctx.send s ik kh
  obtain ⟨_,g⟩ := ctx.later xθ t jk kh
  obtain ⟨_,v⟩ := ctx.use_value q g
  exact ⟨_,_,_,_,_,q,m,v⟩

theoremₛ domains (s : Panel_d D V H x y i a b e)
    (v₀ : FromPanel_d D U V H R x y i a b e u v) : Label_d R x u ∧ Label_d R y v := by
  obtain ⟨_,_,_,_,_,_,_,_,p,_,q⟩ := v₀
  exact ⟨ctx.target_label (ctx.terminal s.rect.left) p,
    ctx.target_label (ctx.terminal s.rect.right) q⟩

theoremₛ two_values (s : Panel_d D V H x y i a b e)
    (l : FromPanel_d D U V H R x y i a b e u v)
    (r : FromPanel_d D U V H R x y i a b e w z) :
    ∃ j c d f, Panel_d D V H x y j c d f ∧
      PanelValue_d R x y j f u v ∧ PanelValue_d R x y j f w z := by
  obtain ⟨_,_,_,_,t,m,p⟩ := l
  obtain ⟨_,_,_,_,t',m',p'⟩ := r
  obtain ⟨j,jh,k,k'⟩ := higher Z ctx.lim t.idx t'.idx
  obtain ⟨_,_,_,h,n⟩ := ctx.send t k jh
  obtain ⟨_,_,_,h',n'⟩ := ctx.send t' k' jh
  obtain ⟨rfl,rfl,rfl⟩ := ctx.send_eq s h h'
    (ctx.send_trans s h.rect m n) (ctx.send_trans s h'.rect m' n')
  exact ⟨j,_,_,_,h,ctx.move_value t h n p,ctx.move_value t' h' n' p'⟩

theoremₛ single (s : Panel_d D V H x y i a b e)
    (l : FromPanel_d D U V H R x y i a b e u v)
    (r : FromPanel_d D U V H R x y i a b e u w) : v = w := by
  obtain ⟨_,_,_,_,h,⟨_,_,p,t,q⟩,_,_,p',t',q'⟩ := ctx.two_values s l r
  obtain rfl := ctx.injective (ctx.terminal s.rect.left) p p'
  obtain rfl := ctx.low.value (ctx.original h.rect.right) h.leg t t'
  exact ctx.value (ctx.terminal s.rect.right) q q'

theoremₛ order (s : Panel_d D V H x y i a b e)
    (l : FromPanel_d D U V H R x y i a b e u v)
    (r : FromPanel_d D U V H R x y i a b e w z) : M.mem u w ↔ M.mem v z := by
  obtain ⟨_,_,_,_,h,⟨_,_,p,t,q⟩,_,_,p',t',q'⟩ := ctx.two_values s l r
  exact (ctx.strict (ctx.terminal s.rect.left) p p').symm.trans
    ((ctx.low.strict (ctx.original h.rect.right) h.leg t t').trans
      (ctx.strict (ctx.terminal s.rect.right) q q'))

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
