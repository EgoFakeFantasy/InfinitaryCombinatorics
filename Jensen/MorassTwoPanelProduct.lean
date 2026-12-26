import MorassTwoPanelGraph

/-! # The induced arrows respect horizontal products

To evaluate a composite at a new point, move the whole triangle
through one leg. Agreement below the last vertex makes the three
image arrows simultaneous.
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


namespace RankedLimit
variable (ctx : RankedLimit Z D N U V H L θ R)
include ctx

theoremₛ promote (s : PanelGraph_d D U V H R x y i a b e g) (z₀ : Edge_d V j d H y)
    (leg : Leg_d U i j m) (ld : Level_d m b d) :
    ∃ c f, PanelGraph_d D U V H R x y j c d f g ∧ Level_d m a c ∧ Image_d m a b e f := by
  obtain ⟨c,d',f,t,_,l,h,k,p⟩ := ctx.advance s leg.1 z₀.lt
  obtain rfl := ctx.top.uniq ctx.hl z₀ t.src.rect.right
  have eq := ctx.through_eq s.src.rect.right z₀ l k leg ld
  exact ⟨c,f,t,eq.1 _ _ (.inr s.src.leg.1) h,eq.2.2 _ _ _ _ (.inl rfl) s.src.leg p⟩

theoremₛ evaluate (s : PanelGraph_d D U V H R x y i a b e g)
    (l : AtRow_d R x i p u) (r : Rd_entry_d u v g) :
    ∃ q, Rd_entry_d p q e ∧ AtRow_d R y i q v := by
  have bn := ctx.original s.src.rect.right
  obtain ⟨_,h⟩ := ctx.low.get bn s.src.leg (ctx.source s.src.rect.left l)
  obtain ⟨_,k⟩ := ctx.point s.src.rect.right (ctx.low.bounds bn s.src.leg h).2
  obtain ⟨_,_,_,_,_,_,a₀⟩ := s.2.1
  exact ⟨_,h,a₀.eq (ctx.natural s h l k) r ▸ k⟩

theoremₛ represent_after (ih : M.mem i H) (xθ : M.mem x θ) (l : Label_d R x u) :
    ∃ j, M.mem i j ∧ M.mem j H ∧ ∃ p, AtRow_d R x j p u := by
  obtain ⟨_,_,v⟩ := ctx.cover xθ l
  obtain ⟨_,t,_⟩ := ctx.site xθ v
  obtain ⟨_,jh,ij,kj⟩ := higher Z ctx.lim ih t.lt
  exact ⟨_,ij,jh,ctx.later xθ v kj jh⟩

theoremₛ products_at (s : PanelGraph_d D U V H R x y i a b e g)
    (t : PanelGraph_d D U V H R y z i b c f h)
    (r : PanelGraph_d D U V H R x z i a c l k) (mul : Product_d e f l)
    (ij : M.mem i j) (jh : M.mem j H) :
    ∃ a' b' c' d m n, PanelGraph_d D U V H R x y j a' b' d g ∧
      PanelGraph_d D U V H R y z j b' c' m h ∧ PanelGraph_d D U V H R x z j a' c' n k ∧
      Product_d d m n := by
  obtain ⟨_,_,_,t',_,leg,lb,lc,w⟩ := ctx.advance t ij jh
  obtain ⟨_,_,s',la,v⟩ := ctx.promote s t'.src.rect.left leg lb
  obtain ⟨_,_,r',la',q⟩ := ctx.promote r t'.src.rect.right leg lc
  obtain rfl := ctx.top.uniq ctx.hl s'.src.rect.left r'.src.rect.left
  have em := ctx.part t.src.rect.right t'.src.rect.right leg lc
  exact ⟨_,_,_,_,_,_,s',t',r',em.2.2.1 _ _ _ _ _ _ _ _ _ (.inl rfl)
    s.src.leg t.src.leg r.src.leg mul v w q⟩

theoremₛ product (s : PanelGraph_d D U V H R x y i a b e g)
    (t : PanelGraph_d D U V H R y z i b c f h)
    (r : PanelGraph_d D U V H R x z i a c l k) (mul : Product_d e f l) :
    Product_d g h k := by
  intro u v w uv vw
  have pt := (ctx.domains s.src (s.read uv)).1
  obtain ⟨_,ij,jh,_,p⟩ := ctx.represent_after s.src.idx (ctx.terminal s.src.rect.left) pt
  obtain ⟨_,_,_,_,_,_,s',t',r',m⟩ := ctx.products_at s t r mul ij jh
  obtain ⟨_,a₁,q⟩ := ctx.evaluate s' p uv
  obtain ⟨_,a₂,o⟩ := ctx.evaluate t' q vw
  exact ctx.natural r' (m _ _ _ a₁ a₂) p o

end RankedLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
